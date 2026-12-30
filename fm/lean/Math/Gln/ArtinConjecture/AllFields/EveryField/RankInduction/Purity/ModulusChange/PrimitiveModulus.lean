import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Unit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOne
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.StageLevelChange
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Point
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Main
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Filter MC
open Gal (frob wildLev)
open ArtinSoluble.L.Op (Witt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

def Reach : F.Lev → F.Lev → Prop := Relation.ReflTransGen fun S T => S.DeepLE T ∧ ∃ w ∉ S.primes, T.primes = insert w S.primes ∧ ¬ IsOfFinOrder (S.toCl (frob w))

theorem Reach.deepLE (h : Reach S T) : S.DeepLE T := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans h.1

theorem reach_step (d : S.DeepLE T) (h : ∀ v ∈ T.primes \ S.primes, ¬ IsOfFinOrder (S.toCl (frob v))) : Reach S T := by
  induction c : T.primes \ S.primes using Finset.induction generalizing S with
  | empty => rw [d.le.antisymm (Th.le_iff.2 (Finset.sdiff_eq_empty_iff_subset.1 c))]; exact .refl
  | insert v s ns ih =>
    have m := c.ge (s.mem_insert_self v)
    obtain ⟨i, j⟩ := Finset.mem_sdiff.1 m
    obtain ⟨S', e⟩ : ∃ S' : F.Lev, S'.primes = insert v S.primes := ⟨S.add v.place, by rw [S.primes_add, F.prime_place]⟩
    have a : S ≤ S' := Th.le_iff.2 (by simp [e])
    have b : S' ≤ T := Th.le_iff.2 (e ▸ Finset.insert_subset i (Th.le_iff.1 d.le))
    have e₂ : T.primes \ S'.primes = s := by rw [e, Finset.sdiff_insert, c, Finset.erase_insert ns]
    refine .head ⟨⟨a, fun w x => d.deep w (b x)⟩, v, j, e, h v m⟩ (ih ⟨b, fun w x y => d.deep w x (mt (a ·) y)⟩ (fun w m f => h w ?_ ?_) e₂)
    · rw [c]; exact Finset.mem_insert_of_mem (e₂ ▸ m)
    · rw [← Th.low_toCl a]; exact (Th.low a).toMonoidHom.isOfFinOrder f

theorem reach_of_vis {X Q} (h : IsVisibleExtension X Q S T) : Reach S T := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .trans ih (reach_step h.1 fun v m => (h.2 v m).1)

theorem Reach.sup (h : Reach S T) (V : F.Lev) : Reach (S ⊔ V) (T ⊔ V) := by
  induction h with
  | refl => exact .refl
  | @tail T T' _ h ih =>
    obtain ⟨d, w, -, ins, inf⟩ := h
    refine .trans ih (reach_step ⟨sup_le_sup_right d.le _, fun v m n => d.deep v (Or.resolve_right m (n <| .inr ·)) (n <| .inl ·)⟩ fun v m f => inf ?_)
    rw [Finset.mem_sdiff, Fld.Lev.mem_primes, Fld.Lev.mem_primes] at m
    obtain rfl : v = w := (Finset.mem_insert.1 (ins ▸ T'.mem_primes.2 (Or.resolve_right m.1 (m.2 <| .inr ·)))).resolve_right fun k => m.2 (.inl (T.mem_primes.1 k))
    have a : T ≤ T ⊔ V := le_sup_left
    rw [← Th.low_toCl a]; exact (Th.low a).toMonoidHom.isOfFinOrder f

theorem reach_both {S' : F.Lev} (d : S.DeepLE T) (d' : S'.DeepLE T) : ∃ V, Reach S V ∧ Reach S' V := by
  obtain ⟨V, a, b, -⟩ := exists_deepLE_vis_tameKer_ne_top (sup_idem S).le d
  obtain ⟨V', a', b', -⟩ := exists_deepLE_vis_tameKer_ne_top (sup_idem S').le d'
  have x := (reach_of_vis b).sup V'
  have y := (reach_of_vis b').sup V
  rw [sup_eq_right.2 (d.le.trans a'.le)] at x
  rw [sup_eq_right.2 (d'.le.trans a.le), sup_comm] at y
  exact ⟨_, .trans (reach_of_vis b) y, .trans (reach_of_vis b') x⟩

theorem Reach.zeta (h : Reach S T) (hS : S.Large) : T.zeta ∉ Ideal.span {(p : T.Λ)} ⊔ tors ℤ_[p] T.LevelClassGroup := by
  suffices T.zeta ∉ ArtinAllFields.BaseChange₃.fib T ℤ_[p] by simpa [ArtinAllFields.BaseChange₃.fib, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span] using this
  have := ArtinAllFields.BaseChange₃.FormalExpansion.charP_residue (p := p) ℤ_[p]
  have K {T : F.Lev} {μ} : μ ∉ ArtinAllFields.BaseChange₃.fib T ℤ_[p] ↔ IsPrimitive μ := by
    obtain ⟨c⟩ := ArtinAllFields.BaseChange₃.FormalExpansion.nonempty_co T.LevelClassGroup
    rw [c.fib_eq]; exact c.red_ne
  induction h with
  | refl => exact ArtinAllFields.BaseChange₃.zeta_notMem hS le_rfl fun _ a b => (b a).elim
  | @tail T V _ h ih =>
    obtain ⟨d, v, -, ins, i⟩ := h
    obtain ⟨c⟩ := ArtinAllFields.BaseChange₃.FormalExpansion.nonempty_co T.LevelClassGroup
    have pr : (ArtinAllFields.BaseChange₃.fib T ℤ_[p]).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (K.2 (.of_isUnit isUnit_one)), fun {a b} => by simp [c.fib_eq]⟩
    obtain ⟨e, he, H⟩ := ArtinAllFields.BaseChange₃.exists_euler d.le
    refine K.2 (.of_push (Fld.Lev.lower d.le) (K.1 (show ArtinAllFields.BaseChange₃.down d.le V.zeta ∉ _ from he ▸ pr.mul_notMem ((H _ pr).2 fun w a b k => ?_) ih)))
    obtain rfl : F.prime w = v := (Finset.mem_insert.1 (ins ▸ V.prime_mem_primes.2 a)).resolve_right (mt T.prime_mem_primes.1 b)
    obtain ⟨x, hx⟩ : ∃ x : F.G, x.1 • w = (F.prime w).place := ⟨⟨_, F.mover_mem w⟩, F.mover_smul w⟩
    have m : (frob (F.prime w)).1 ∈ (x.1 • w).D := by rw [hx]; exact (Annihilation.isFrob _).mem_D
    replace k := k (x⁻¹ * frob (F.prime w) * x) (Place.mem_D_smul.1 m)
    rw [map_mul T.toCl, map_mul T.toCl, map_inv, inv_mul_cancel_comm] at k
    exact K.2 (isPrimitive_aeval i (P := .X - 1) (by simpa using Polynomial.X_sub_C_ne_zero (1 : ResidueField ℤ_[p]))) (by simpa using k)

variable {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [B.Over F.G] (O : Type) [CommRing O] [IsScal p O] [Algebra ℤ_[p] O] [Algebra (Witt p) O] [Ints p O] [Fits p O]

omit [B.Over F.G] [Algebra ℤ_[p] O] [Algebra (Witt p) O] [Ints p O] [Fits p O] in
theorem small_one (l : 𝔬.X ≤ T) : MC.Small T (1 : MatRep F.G Unit O) := by
  refine ⟨.one (IsScal.p_mem (O := O)), by simp, ?_⟩
  obtain ⟨_, ⟨v, m, rfl⟩, n⟩ := Set.exists_of_ssubset 𝔬.wild_lt
  refine ⟨v.place, l (𝔬.X.mem_primes.1 m), fun w => n ?_⟩
  have := (𝔫.stagePlace_wild v 0).1.2 w
  simp only [ArtinAllFields.Cx.wild, Set.mem_setOf_eq, Nat.cast_mul] at this ⊢; exact Ideal.mul_mem_right _ _ this

theorem reach_Xi (l : 𝔬.X ≤ S) : ∃ T, Reach S T ∧ IsPrimitive (Xi B 𝔨.s Ints.unr (1 : MatRep F.G Unit O) T) := by
  obtain ⟨T, v, γ, -, h⟩ := exists_primitive B 𝔨.s (Ints.unr (O := O)) (small_one 𝔬 O l) (sup_le l l) (Th.X_fixed 𝔬)
  exact ⟨T, reach_of_vis v, .of_push γ h⟩

theorem primitive_lim (l : 𝔬.X ≤ T) (h : IsPrimitive (Xi B 𝔨.s Ints.unr (1 : MatRep F.G Unit O) T)) {T'} (st : Stages T T') :
    ∃ a : 𝔸 (UltraRing O) T.LevelClassGroup, IsPrimitive a ∧ MC.IsLim (fun m => 𝔬.one O (T' m)) a := by
  have hK := Th.fixedField 𝔫
  have md := (stages_const hK (Th.X_fixed 𝔬)).mod hK st l
  have wl (V : F.Lev) : wildLev F ≤ V := V.isLevel.2
  obtain ⟨N, po⟩ := 𝔬.hasPole (fun w m => Th.X_fixed 𝔬 w (wl _ m)) (by simp) (𝔬.isEig_one (W := O))
  obtain ⟨a, lim, -⟩ := existsUnique_isLim (a' := fun m => 𝔬.one O (T' m)) hK st (md.mono fun m k => po _ ⟨sup_le k.1 (wl _), k.2⟩)
  obtain ⟨b, ub, sel⟩ := 𝔬.isSelmer_one (W := O)
  have rl : RepLim (fun _ => (1 : MatRep F.G Unit O)) 1 := fun s i k e => by
    have : ∀ᶠ m in NatHyperfilter, (ofAbsGaloisRat p (s m) ∈ F.G ↔ ofSeq p s ∈ F.G) := DeterminantLimit.ae_iff.1 (DeterminantLimit.ofSeq_mem hK)
    filter_upwards [this] with m h
    by_cases c : ofSeq p s ∈ F.G <;> simp [MatRep.extZero, h, c]
  obtain ⟨u, uu, e⟩ := MC.IsLim.sim B 𝔨.s Ints.unr hK st (small_one 𝔬 O l) (md.mono fun _ k => small_one 𝔬 O k.1) rl lim (Th.X_fixed 𝔬) l b (.of_forall fun _ _ => rfl)
    (md.mono fun _ => sel _) (small_one 𝔬 O le_rfl) (Th.X_fixed 𝔬)
  refine ⟨a, ?_, lim⟩
  rw [e]
  exact isPrimitive_mul.2 ⟨.of_isUnit (uu.map _), (isPrimitive_mapCoeff _).2 (isPrimitive_mul.2 ⟨.of_isUnit (ub.map _), h⟩)⟩

theorem exists_terms {R : Type} [CommRing R] [IsCNL R] (hK : IsFixedField F.G) {T'} (st : Stages T T') {θ : MC.Sys F R} {a : 𝔸 _ T.LevelClassGroup} (lim : MC.IsLim (fun m => θ (T' m)) a) (U g j) :
    ∃ c, ThetaCoefficientIndex.Terms ⟨T, U, g, j⟩ c ∧ co a U g j = UltraRing.mk fun m => (c m).of θ := by
  obtain ⟨f, k⟩ : ∃ f : ∀ m, (T' m).LevelClassGroup →ₜ* T.LevelClassGroup ⧸ U.toSubgroup, ∀ s, ofSeq p s ∈ F.G →
    ∀ᶠ m in NatHyperfilter, f m (cl F.G (T' m).set (ofAbsGaloisRat p (s m))) = cl F.G T.set (ofSeq p s) := (DeterminantLimit.fseq hK st).exists_quo U
  replace k (s : ℕ → GQ) : ∀ᶠ m in NatHyperfilter, f m (cl F.G (T' m).set (ofAbsGaloisRat p (s m))) = cl F.G T.set (ofSeq p s) := by
    by_cases i : ofSeq p s ∈ F.G; · exact k s i
    filter_upwards [Ultrafilter.eventually_not.2 (mt (DeterminantLimit.ofSeq_mem hK).2 i)] with m j
    rw [cl, cl, dif_neg i, dif_neg j]; exact map_one _
  obtain ⟨x, e⟩ := T.recCl_surjective g
  rw [ArtinAllFields.Cx.GlobalReciprocity.recCl_eq, ArtinAllFields.Cx.GlobalReciprocity.rc_apply, ← cl_coe] at e
  obtain ⟨t, rfl⟩ : ∃ t, cl F.G T.set (ofSeq p t) = g := ⟨_, e⟩
  refine ⟨fun m => ⟨T' m, DeterminantLimit.openKernel (f m), cl _ _ (ofAbsGaloisRat p (t m)), j⟩, ⟨st, fun _ => rfl, fun s => ?_⟩, (lim U (fun m => DeterminantLimit.openKernel (f m)) (fun s => ?_) t).2 j⟩ <;>
    refine (eventually_const (f := (NatHyperfilter : Filter ℕ))).symm.trans (eventually_congr ?_) <;> filter_upwards [k s, k t] with m a b
  · exact ((MonoidHom.div_mem_ker_iff (f m).toMonoidHom).trans ((a.congr b).trans QuotientGroup.eq_iff_div_mem)).symm
  · exact (a.congr_left.trans (QuotientGroup.eq_one_iff _)).symm

theorem witt_local {R : Type} [CommRing R] (nu : ¬ IsUnit (p : R)) (f : Witt p →+* R) : IsLocalHom f :=
  ⟨fun a u => by_contra fun n => nu (map_natCast f p ▸ isUnit_of_dvd_unit (map_dvd f (Ideal.mem_span_singleton.1 (EF.Op.WittRing.max_eq.le n))) u)⟩

variable [IsScal p (Witt p)]

theorem primitive_witt {R : Type} [CommRing R] [IsScal p R] (l : 𝔬.X ≤ T) (f : Witt p →+* R) {j j'} (e : f.comp j = j') (h : IsPrimitive (Xi B 𝔨.s j' (1 : MatRep F.G (Fin 1) R) T)) :
    IsPrimitive (Xi B 𝔨.s j (1 : MatRep F.G Unit (Witt p)) T) := by
  have s := small_one 𝔬 R l
  have := witt_local (IsScal.p_mem (O := R)) f
  obtain ⟨b, hb, H⟩ := Xi_prod B 𝔨.s j' (x := (1 : MatRep F.G (Fin 1) R)) ⟨.one s.1.1, by simp, s.3⟩ le_rfl (fun _ => 1) (fun _ => by convert s; ext; simp [MatRep.ofChar])
    (fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩) fun g => by rw [MonoidHom.one_apply, Matrix.charpoly_one]; simp
  obtain ⟨u, hu, k⟩ := H T le_rfl
  rw [show T.desc (1 : F.G →* Rˣ) = 1 from MonoidHom.ext fun c => by rw [← T.toCl_out c, T.desc_toCl fun _ _ => rfl]; rfl, Det.tw_one, RingHom.id_apply, Fin.prod_univ_one] at k
  rw [← MC.CoreGluing.primitive_Xi (B := B) (t := 𝔨.s) (j := j) (f := f) (small_one 𝔬 _ l), e, show (1 : MatRep F.G Unit (Witt p)).map f = 1 from MonoidHom.ext fun _ => f.mapMatrix.map_one, k]
  exact isPrimitive_mul.2 ⟨.of_isUnit ((hu.map _).mul (hb.map _)), h⟩

variable [Algebra ℤ_[p] (Witt p)]

omit [B.Over F.G] in
theorem exists_scalar {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (st : Sh.IsSt p A) {c : ThetaCoefficientIndex F} {V} (md : MC.Mod 𝔬.X c.S) (le : V ⊆ 𝔫.lev c.S 0) (full : MainConjecturePropagation.ThetaPropagation.Full V)
    {δ : Fin 1 → (ArtinAllFields.Cx.Af 𝔫.K)ˣ →* Aˣ} (ch : ArtinAllFields.Cx.IsChar p V δ) (sm : ∀ a, IsNilpotent ((δ 0 a).1 - 1)) :
    ∃ r, MainConjecturePropagation.ThetaPropagation.IsScalar δ (𝔬.patchedTheta.op A 0 V c) r ∧ ¬ IsUnit (r - algebraMap _ A (c.of (𝔬.one (Witt p)))) := by
  obtain ⟨m, s, rd⟩ := MainConjecturePropagation.ThetaPropagation.exists_one 𝔬 (Witt p) st.nil st (.id A) md le full c.U ch sm
  have self : (𝔬.patchedTheta.op A 0 V c).push (.id A) V = 𝔬.patchedTheta.op A 0 V c := by rw [Th.zet_op_eq_push_raw_op, PurityFamilies.push_push _ _ _ subset_rfl subset_rfl, RingHom.id_comp]
  refine ⟨_, self ▸ s c.g c.k, fun u => ?_⟩
  have := st.isLocal
  obtain ⟨k, _, ⟨z⟩⟩ : ∃ (k : Type) (_ : Field k), Nonempty (A →+* k) := ⟨_, inferInstance, ⟨residue A⟩⟩
  have nil : IsNilpotent (p : k) := by simpa using st.nil.map z
  have : IsCNL k := {}
  have : PComplete p k := .of_isNilpotent nil
  have := witt_local nil.not_isUnit (z.comp (algebraMap _ A))
  have e := rd k (z.comp (algebraMap _ A)) z 1 (fun _ => rfl) ⟨by simp, ⟨.const 1, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun a => by
    have := ((sm (ArtinAllFields.Cx.part V a)).map z).eq_zero
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this⟩ c.g c.k
  rw [Det.tw_one, RingHom.id_apply, Th.coeff_measureRingMap_eq_map] at e
  exact (u.map z).ne_zero ((map_sub ..).trans (sub_eq_zero.2 e))

theorem primitive_of [Ints p (Witt p)] [Fits p (Witt p)] (l : 𝔬.X ≤ T) (h : IsPrimitive (Xi B 𝔨.s Ints.unr (1 : MatRep F.G Unit (Witt p)) T))
    {Λ R : Type} [CommRing Λ] [IsCNL Λ] [Algebra (Witt p) Λ] [CommRing R] [IsCNL R] [PComplete p R] (nu : ¬ IsUnit (p : Λ)) (G : Pat.OO Λ →+* R) (loc : IsLocalHom G) {μ : 𝔸 R T.LevelClassGroup}
    (H : ∀ U g k c, ThetaCoefficientIndex.Terms ⟨T, U, g, k⟩ c → ∃ r, co μ U g k = G (Sh.lim Λ r) ∧ ∀ᶠ i : Pat.StageIndex₂ in Pat.StageUltrafilter₃, ¬ IsUnit (r i - algebraMap _ _ ((c i.2).of (𝔬.one (Witt p))))) : IsPrimitive μ := by
  obtain ⟨T', st⟩ := exists_stages (Th.fixedField 𝔫) T
  obtain ⟨a, pr, lim⟩ := primitive_lim 𝔬 _ l h st
  have := witt_local nu (algebraMap _ Λ)
  obtain ⟨f, _, hf⟩ : ∃ f : UltraRing (Witt p) →+* R, IsLocalHom f ∧ ∀ w, f (UltraRing.mk w) = G (Pat.ultraLimitHom Λ fun i => algebraMap _ _ (w i.2)) :=
    ⟨G.comp (((UltraRing.mk (A := UltraRing Λ)).comp (Pi.constRingHom ℕ _)).comp (UltraRing.map (algebraMap _ Λ))),
      ⟨fun _ u => IsUnit.of_map (UltraRing.map (algebraMap _ Λ)) _ ((UltraRing.isUnit_mk (A := UltraRing Λ)).1 (loc.1 _ u)).exists.choose_spec⟩, fun _ => rfl⟩
  have := isCNL_of_surjective_of_nontrivial _ (residue_surjective (R := R))
  suffices e : measureRingMap (residue R) μ = measureRingMap (residue R) (measureRingMap f a) from
    (isPrimitive_mapCoeff (𝕆.map (residue R))).1 (show IsPrimitive (measureRingMap (residue R) μ) from e ▸ (isPrimitive_mapCoeff _).2 ((isPrimitive_mapCoeff _).2 pr))
  refine MC.CoreGluing.ext_co fun U g k => ?_
  obtain ⟨c, tm, e⟩ := exists_terms (Th.fixedField 𝔫) st lim U g k
  obtain ⟨r, e', ev⟩ := H U g k c tm
  choose s hs using fun i => Ideal.Quotient.mk_surjective (r i)
  obtain rfl : Sh.red Λ s = r := funext hs
  rw [Th.coeff_measureRingMap_eq_map, Th.coeff_measureRingMap_eq_map, Th.coeff_measureRingMap_eq_map, e, e', hf, Sh.lim_red, ← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub, residue_eq_zero_iff]
  have mem {C : Type} [CommRing C] [IsCNL C] {x : ℕ → C} (h : ∀ᶠ m in NatHyperfilter, x m ∈ maximalIdeal C) : UltraRing.mk x ∈ maximalIdeal _ := by
    rw [← pow_one (maximalIdeal _)] at h ⊢; exact UltraRing.mk_mem_pow.2 h
  have mem₂ (x : Pat.StageIndex₂ → Λ) (h : ∀ᶠ i in Pat.StageUltrafilter₃, ¬ IsUnit (x i)) : ¬ IsUnit (Pat.ultraLimitHom Λ x) :=
    mem (x := fun j => UltraRing.mk fun m => x (j, m)) ((eventually_bind.1 h).mono fun _ k => mem k)
  refine fun u => mem₂ _ (ev.mono fun i n u => ?_) (loc.1 _ u)
  exact n (u.map (Ideal.Quotient.mk (maximalIdeal Λ ^ (i.1 + 1))))

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
