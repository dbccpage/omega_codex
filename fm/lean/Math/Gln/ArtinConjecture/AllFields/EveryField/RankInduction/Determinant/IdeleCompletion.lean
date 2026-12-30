import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LocusDeterminant
open _root_.ArtinAllFields.Cx Function Sh IsLocalRing ArtinSoluble.CA Gal
open ArtinSoluble hiding eps
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {B G H : Type} [CommRing B] [IsCNL B] [CommGroup G] [CommGroup H]

variable (B H) in
def small : Subgroup (H →* Bˣ) := ⨅ h, ((Units.map (residue B).toMonoidHom).comp (MonoidHom.eval h)).ker

theorem mem_small {χ} : χ ∈ small B H ↔ ∀ h, (χ h).1 - 1 ∈ maximalIdeal B :=
  Subgroup.mem_iInf.trans (forall_congr' fun _ => Units.ext_iff.trans (Ideal.Quotient.eq (y := 1)))

theorem isCont [TopologicalSpace H] [IsFiniteZpModule p H] (hp : (p : B) ∈ maximalIdeal B) (χ : H →* B) (sm : ∀ h, χ h - 1 ∈ maximalIdeal B) : IsCont B χ :=
  (isCont_char_iff (χ := χ.toHomUnits)).2 fun r =>
    let ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := χ.toHomUnits) hp sm r
    Filter.mem_of_superset U.mem_nhds_one hU

theorem exists_complete (f : G →* H) (P : ℕ → Subgroup H) (an : Antitone P) (dn : ∀ (h : H) k, ∃ a, (f a : H ⧸ P k) = h) {ψ} (sm : ψ ∈ small B G)
    (c : ∀ k a, f a ∈ P k → (ψ a).1 - 1 ∈ maximalIdeal B ^ k) : ∃ χ ∈ small B H, ∀ a, χ (f a) = ψ a := by
  choose s hs using dn
  let π k := Ideal.Quotient.mk (maximalIdeal B ^ k)
  have md {k x y} : x ≡ y [SMOD (maximalIdeal B ^ k • ⊤ : Ideal B)] ↔ π k x = π k y := by rw [smul_eq_mul, Ideal.mul_top]; rfl
  have cg {k a b} (e : (f a : H ⧸ P k) = f b) : π k (ψ a) = π k (ψ b) := Ideal.Quotient.eq.2 <| by
    simpa [mul_sub] using Ideal.mul_mem_left _ (ψ b).1 (c k (b⁻¹ * a) (by simpa using QuotientGroup.eq.1 e.symm))
  choose χ hχ using fun h => IsPrecomplete.prec' (I := maximalIdeal B) (fun k => (ψ (s h k)).1) fun l =>
    md.2 (cg ((hs h _).trans (QuotientGroup.eq.2 (an l (QuotientGroup.eq.1 (hs h _).symm)))))
  simp only [md] at hχ
  have ex {x y} (e : ∀ k, π k x = π k y) : x = y := (IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)).2 fun k => md.2 (e k)
  have e (a) : χ (f a) = ψ a := ex fun k => (hχ _ k).symm.trans (cg (hs _ k))
  refine ⟨MonoidHom.toHomUnits ⟨⟨χ, by simpa using e 1⟩, fun a b => ex fun k => ?_⟩, mem_small.2 fun h => ?_, fun a => Units.ext (e a)⟩
  · simpa only [map_mul, Units.val_mul, hχ] using @cg k (s (a * b) k) (s a k * s b k) (by simp [hs])
  · have := Ideal.Quotient.eq.1 (hχ h 1).symm
    rw [pow_one] at this
    simpa using add_mem this (mem_small.1 sm (s h 1))

variable (v : S.primes)

theorem incl_lim (a) : S.incl v.1 (S.proj v (D.lim S a)) = D.lim S fun m => part {D.pl v m} (a m) := by
  rw [D.lim_part]
  refine S.ext_proj fun w => ?_
  obtain rfl | ne := eq_or_ne w v
  · rw [S.proj_incl, S.proj_part, if_pos (by exact .of_forall fun _ => rfl)]
  · rw [S.proj_incl_of_ne (by grind), S.proj_part, if_neg <| by exact fun h => ne (Subtype.ext ((D.existsUnique_prime (D.pl v)).unique h (.of_forall fun _ => rfl)))]

theorem proj_eq_one {a} (h : ∀ m, part {D.pl v m} (part (wild p D.K) a) = 1) : S.proj v (D.toH S a) = 1 := by
  simpa only [S.proj_incl, map_one, FixedFieldPlaces.wildPartLimit_apply] using congrArg (S.proj v) ((incl_lim D v _).trans ((congrArg _ (funext h)).trans (map_one (D.lim S))))

theorem proj_tame (v : Tame S) (a) : S.proj v.1 (D.toH S a) = 1 := proj_eq_one D _ fun m => by
  rw [part_part, Set.singleton_inter_eq_empty.2 (mt (D.stagePlace_wild _ m).1.1 v.2), ArtinAllFields.Cx.Lc.part_empty]

theorem loc_eq_toH_of_mem {T : F.Lev} {w} (m : w ∈ T) {g : F.G} {a} (e : T.loc w g = D.toH T a) : S.loc w g = D.toH S a := by
  simpa only [Fld.Lev.levelNormHom_loc _ _ _ m g.2, FixedFieldPlaces.wildPartLimit_apply, D.map_lim_eq_lim_part, part_part, fun m => Set.inter_eq_right.2 (D.isLev T m).wild] using congrArg (T.mapH S le_rfl) e

section
variable {v} (w : Wild v.1)
include w

theorem proj_pow (k : ℕ) (a) : S.proj v (D.lim S a) ∈ (powMonoidHom (p ^ k)).range ↔ ∀ᶠ m in NatHyperfilter, ∃ y, y ^ p ^ k = part {D.pl v 0} (a m) := by
  have := FixedFieldPlaces.lim_pow D S k fun m => part {D.pl v m} (a m)
  have e (m) : D.lev S m ∩ {D.pl v m} = {D.pl v 0} := by
    rw [← (D.stagePlace_wild v m).2.2 w]; exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 ⟨_, v.2, rfl⟩)
  simp only [← incl_lim, part_part, e] at this
  rw [← this]
  exact ⟨fun ⟨y, e⟩ => ⟨S.incl _ y, by rw [← e, ← map_pow]; rfl⟩, fun ⟨y, e⟩ => ⟨S.proj v y, by rw [powMonoidHom_apply, ← map_pow, e, S.proj_incl]⟩⟩

theorem inter_wild : {D.pl v 0} ∩ wild p D.K = {D.pl v 0} := Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ((D.stagePlace_wild v 0).1.2 w))

theorem proj_toH_mem_range_pow_iff (k : ℕ) (a) : S.proj v (D.toH S a) ∈ (powMonoidHom (p ^ k)).range ↔ ∃ y, y ^ p ^ k = part {D.pl v 0} a := by
  rw [FixedFieldPlaces.wildPartLimit_apply, proj_pow D w, Filter.eventually_const, part_part, inter_wild D w]

theorem exists_near (h : v.1.H) (k : ℕ) : ∃ a, (S.proj v (D.toH S a) : v.1.H ⧸ (powMonoidHom (p ^ k) : v.1.H →* _).range) = h := by
  obtain ⟨a, rfl⟩ : ∃ a, S.proj v (D.lim S a) = h := (D.lim_surjective S (S.incl v.1 h)).imp fun a e => by rw [e, S.proj_incl]
  have := Subgroup.quotient_finite_of_isOpen _ (IsFiniteZpModule.isOpen_range_pow (G := v.1.H) k)
  obtain ⟨c, e⟩ := (Ultrafilter.eventually_exists_iff (f := NatHyperfilter) (P := fun c m =>
    (S.proj v (D.toH S (a m)) : v.1.H ⧸ (powMonoidHom (p ^ k) : v.1.H →* _).range) = c)).1 (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨m, rfl⟩ := e.exists
  use a m
  simp only [QuotientGroup.eq_iff_div_mem, ← map_div, proj_toH_mem_range_pow_iff D w] at e
  rw [eq_comm, QuotientGroup.eq_iff_div_mem, FixedFieldPlaces.wildPartLimit_apply, ← map_div, ← map_div, proj_pow D w]
  simpa only [Pi.div_apply, map_div, part_part, inter_wild D w] using e

theorem dense : DenseRange fun a => S.proj v (D.toH S a) := fun h => mem_closure_iff_nhds_one.2 fun _ m => by
  obtain ⟨U, le⟩ := IsFiniteZpModule.exists_openSubgroup m
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem U
  obtain ⟨a, e⟩ := exists_near D w h k
  obtain ⟨y, e⟩ := QuotientGroup.eq_iff_div_mem.1 e
  exact ⟨_, ⟨a, rfl⟩, e ▸ le (hk y)⟩

theorem exists_ext (hp : (p : B) ∈ maximalIdeal B) {ψ} (sm : ψ ∈ small B (Af D.K)ˣ) (at_ : ∀ a, ψ (part {D.pl v 0} a) = ψ a) :
    ∃ χ ∈ small B v.1.H, ∀ a, χ (S.proj v (D.toH S a)) = ψ a := by
  refine exists_complete ((S.proj v).toMonoidHom.comp (D.toH S)) (fun k => (powMonoidHom (p ^ k)).range)
    (antitone_nat_of_succ_le fun k _ ⟨y, e⟩ => ⟨y ^ p, by simp [← e, pow_succ', pow_mul]⟩) (exists_near D w) sm fun k a m => ?_
  obtain ⟨y, e⟩ := (proj_toH_mem_range_pow_iff D w k a).1 m
  rw [← at_, ← e]
  exact Ideal.pow_le_pow_right k.le_succ (by simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp (SModEq.sub_mem.2 (mem_small.1 sm y)) k))

theorem small_ext (hp : (p : B) ∈ maximalIdeal B) (χ χ' : v.1.H →* B) (s : ∀ h, χ h - 1 ∈ maximalIdeal B) (s' : ∀ h, χ' h - 1 ∈ maximalIdeal B)
    (e : ∀ a, χ (S.proj v (D.toH S a)) = χ' (S.proj v (D.toH S a))) (h) : χ h = χ' h :=
  (dense D w).induction_on h ((isCont hp χ s).isClosed_eq (isCont hp χ' s')) e
end

def ab (v : F.Prime) : Dec v →ₜ* v.H :=
  (toCl v.D .univ).comp ⟨.mk' (fun g => ⟨g.1.1, g.2, g.1.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem cl_eq {v : F.Prime} (a : Dec v) : cl v.D .univ a.1.1 = ab v a := cl_of_mem _
theorem loc_eq {v : F.Prime} (a : Dec v) : S.loc v.place a.1 = S.incl v (ab v a) := by rw [S.loc_place, cl_eq]

theorem dense_weil (w : Wild v.1) : Dense {g : Dec v.1 | ∃ a, S.loc v.1.place g.1 = D.toH S a} := by
  have su : Surjective (ab v.1) := (toCl_surjective _ _).forall.2 fun g => ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩
  have : CompactSpace (Dec v.1) := isCompact_iff_compactSpace.1
    (show IsClosed (Dec v.1 : Set F.G) from v.1.place.isClosed_D.preimage continuous_subtype_val).isCompact
  have d := Dense.preimage (dense D w) (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := ab v.1)
    ((map_continuous (ab v.1)).isClosedMap.isQuotientMap (map_continuous (ab v.1)) su)).isOpenMap
  refine d.mono ?_
  rintro g ⟨a, e⟩
  use part {D.pl v 0} a
  rw [loc_eq, ← e]
  exact (incl_lim D v _).trans (congrArg (D.lim S) (funext fun m => by simp [part_part, (D.stagePlace_wild v m).2.2 w, Set.inter_comm]))

theorem exists_tame (hp : (p : B) ∈ maximalIdeal B) (dp : S.IsDeep) (v : Tame S) {a b : B} (ha : a - 1 ∈ maximalIdeal B) (hb : b - 1 ∈ maximalIdeal B) :
    ∃ χ ∈ small B v.1.1.H, χ (S.proj v.1 v.φ) = a ∧ χ (S.proj v.1 v.τ) = b := by
  have d := (dp _ (S.mem_primes.1 v.1.2)).resolve_left v.2
  have t := FixedFieldPlaces.isTau_tau v.2
  have φ := FixedFieldPlaces.isFrob_frob v.1.1
  obtain ⟨f, fτ, fφ, -⟩ := Marked.IsDeep.exists_coords (K := F.K) (q := ⟨v.1.1.place, Gal.tau v.1.1, Gal.frob v.1.1⟩) ⟨{ moving := d.1, isTau := t, isFrob := φ }, d⟩
  let f₁ : v.1.1.D →ₜ* (Fin 2 → Multiplicative ℤ_[p]) := .comp ⟨.mk' (fun x => ![.ofAdd x.toAdd.1, .ofAdd x.toAdd.2]) fun _ _ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    continuous_pi (Fin.forall_fin_two.2 ⟨continuous_fst, continuous_snd⟩)⟩ f
  obtain ⟨g, hg⟩ := Cl.exists_lift (S := .univ) (fun a ne => (not_forall.1 (mt IsFiniteZpModule.eq_one ne)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f₁ (by simp)
  have k (x : v.1.1.D) : g (S.proj v.1 (S.loc v.1.1.place x)) = ![.ofAdd (f x).toAdd.1, .ofAdd (f x).toAdd.2] := by
    rw [S.loc_place, S.proj_incl, show cl v.1.1.D .univ x = toCl _ _ x from dif_pos x.2, hg]; rfl
  obtain ⟨χ, sm, e⟩ := Fr.exists_char hp ![b - 1, a - 1] (Fin.forall_fin_two.2 ⟨hb, ha⟩)
  refine ⟨.mk' (fun h => χ (g h)) fun _ _ => by rw [map_mul g]; exact map_mul χ _ _, mem_small.2 fun _ => sm _, ?_, ?_⟩
  · refine .trans (congrArg (fun x => (χ x).1) ((k ⟨_, φ.mem_D, φ.1⟩).trans ?_)) ((e 1).trans (add_sub_cancel ..))
    rw [fφ _ rfl]; exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · refine .trans (congrArg (fun x => (χ x).1) ((k ⟨_, Place.I_le_D _ t.1.1, t.1.2⟩).trans ?_)) ((e 0).trans (add_sub_cancel ..))
    rw [fτ _ rfl]; exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem exists_modify (hp : (p : B) ∈ maximalIdeal B) (dp : S.IsDeep) {Ω} (sm : Ω ∈ small B S.H) {a b : Tame S → B} (ha : ∀ v, a v - 1 ∈ maximalIdeal B)
    (hb : ∀ v, b v - 1 ∈ maximalIdeal B) :
    ∃ Ω' ∈ small B S.H, (∀ v : Tame S, Ω' v.φ = a v) ∧ (∀ v : Tame S, Ω' v.τ = b v) ∧ ∀ h, (∀ v : Tame S, S.proj v.1 h = 1) → Ω' h = Ω h := by
  choose χ s eφ eτ using fun v => exists_tame hp dp v (ha v) (hb v)
  let Ω' := Ω * ∏ v : Tame S, (χ v).comp (S.proj v.1).toMonoidHom / Ω.comp ((S.incl v.1.1).comp (S.proj v.1)).toMonoidHom
  have ap (h) : Ω' h = Ω h * ∏ v : Tame S, χ v (S.proj v.1 h) / Ω (S.incl v.1.1 (S.proj v.1 h)) := congrArg (Ω h * ·) (MonoidHom.finsetProd_apply ..)
  have k (v : Tame S) (g) : Ω' (S.loc v.1.1.place g) = χ v (S.proj v.1 (S.loc v.1.1.place g)) := by
    rw [ap, S.loc_place, Fintype.prod_eq_single v fun u e => by rw [S.proj_incl_of_ne (by grind)]; simp, S.proj_incl, mul_div_cancel]
  exact ⟨Ω', mul_mem sm (prod_mem fun v _ => div_mem (mem_small.2 fun _ => mem_small.1 (s v) _) (mem_small.2 fun _ => mem_small.1 sm _)),
    fun v => (congrArg _ (k v _)).trans (eφ v), fun v => (congrArg _ (k v _)).trans (eτ v), fun h e => by simp [ap, e]⟩

end ArtinAllFields.EF.RankInduction₂.LocusDeterminant
