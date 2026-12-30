import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.CharacterFamilies.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
open ArtinSoluble ArtinSoluble.CA Gal Gal.CharacterFamilies IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {O M : Type} [CommRing O] [IsScal p O] [CommGroup M] {D : Setting p} {A : D.Cls} {n N : ℕ} (S : D.K.Lev) (χ : Fin N → D.K.G →* M)

def deep : Subgroup S.H := (S.part {v | Wild v.1}).toMonoidHom.ker
def chr (I : S.primes → Finset (Fin N)) : S.H →* M := (S.sum χ).comp (S.torusElementOfFamily I)
def reach (K : Subgroup S.H) : Subgroup D.K.G := ((deep S ⊓ K).map S.art.toMonoidHom).comap (S.toCl : D.K.G →* S.LevelClassGroup)
variable {S χ} {K : Subgroup S.H} {g : D.K.G}

theorem chr_apply (I a) : chr S χ I a = ∏ i, S.desc (χ i) (S.art (S.part {v | i ∈ I v} a)) := by simp [chr, Fld.Lev.sum, Fld.Lev.torusElementOfFamily]

theorem part_loc (V : Set S.primes) (v : S.primes) (g) [Decidable (v ∈ V)] : S.part V (S.loc v.1.place g) = if v ∈ V then S.loc v.1.place g else 1 := S.ext_proj fun u => by
  rw [S.proj_part, apply_ite (S.proj u), map_one, S.loc_place]
  obtain rfl | e := eq_or_ne u v
  · congr
  · simp [S.proj_incl_of_ne (Subtype.val_injective.ne e)]

theorem part_deep {a} (d : a ∈ deep S) {V V' : Set S.primes} (h : ∀ v, ¬ Wild v.1 → (v ∈ V ↔ v ∈ V')) : S.part V a = S.part V' a := S.ext_proj fun v => by
  have := congrArg (S.proj v) (show S.part {v | Wild v.1} a = 1 from d)
  simp only [S.proj_part] at this ⊢
  by_cases w : Wild v.1
  · simp [show S.proj v a = 1 by simpa [w] using this]
  · simp only [h v w]

theorem chr_loc (h : ∀ i, S.Has (χ i)) (I) (v : S.primes) (m : g ∈ Dec v.1) : chr S χ I (S.loc v.1.place g) = ∏ i ∈ I v, χ i g := by
  rw [chr_apply, ← Finset.prod_ite_mem_eq (I v)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases e : i ∈ I v
  · rw [part_loc, if_pos (by exact e), if_pos e, S.artin_loc (S.mem_primes.1 v.2) g m, S.desc_toCl (h i)]
  · simp [part_loc, e]

theorem mem_reach : g ∈ reach S K ↔ ∃ a, (a ∈ deep S ∧ a ∈ K) ∧ S.art a = S.toCl g := .rfl
theorem closed_reach (h : IsClosed (K : Set S.H)) : IsClosed (reach S K : Set D.K.G) :=
  (((isClosed_eq (S.part {v | Wild v.1}).continuous (continuous_const (y := 1))).inter h).isCompact.image S.art.continuous).isClosed.preimage (f := S.toCl) continuous_quot_mk
theorem clKer_le_reach : clKer D.K.G S.set ≤ reach S K := fun g m => mem_reach.2 ⟨1, ⟨one_mem _, one_mem _⟩, (map_one _).trans ((QuotientGroup.eq_one_iff g).2 m).symm⟩
theorem loc_deep (v : S.primes) (n : ¬ Wild v.1) (g) : S.loc v.1.place g ∈ deep S := (part_loc {v | Wild v.1} v g).trans (if_neg n)
theorem loc_reach (v : S.primes) (n : ¬ Wild v.1) (m : g ∈ Dec v.1) (k : S.loc v.1.place g ∈ K) : g ∈ reach S K :=
  mem_reach.2 ⟨_, ⟨loc_deep v n g, k⟩, S.artin_loc (S.mem_primes.1 v.2) g m⟩

theorem exists_deep (l1 : S.L1) (e : D.K.ε g = 1) : ∃ a ∈ deep S, S.art a = S.toCl g := by
  refine (mem_reach.1 (mem_of_l1 (V := {w | w ∈ S.primes ∧ Deep w}) (fun η hη h => l1 η hη fun w hw d g hg => ?_) (closed_reach (S := S) (K := ⊤) isClosed_univ)
    clKer_le_reach (fun _ h => h.2) (fun w h g m => loc_reach ⟨w, h.1⟩ h.2.not_wild m trivial) e)).imp fun _ h => ⟨h.1.1, h.2⟩
  let m : D.K.G := ⟨_, D.K.mover_mem w⟩
  have := hη.1 (m * g * m⁻¹) m
  rw [h (D.K.prime w) ⟨S.mem_primes.2 (by rw [← D.K.mover_smul]; exact (S.isLevel.stable.smul_mem_iff m.2).2 hw), deep_prime d⟩ (m * g * m⁻¹) (conj_mem_Dec hg)] at this
  simpa [hη.1 m g] using this

theorem exists_raise {T : D.K.Lev} (l : S ≤ T) (has : ∀ i, S.Has (χ i)) (I : T.primes → Finset (Fin N)) {a} (d : a ∈ deep S) :
    ∃ b ∈ deep T, ∃ g, T.toCl g = T.art b ∧ S.toCl g = S.art a ∧ chr T χ I b = chr S χ (fun v => I ⟨v, primes_subset.2 l v.2⟩) a := by
  obtain ⟨x, m, rfl⟩ : ∃ x : S.primes → D.K.G, (∀ v, x v ∈ Dec v.1) ∧ a = ∏ v : S.primes with ¬ Wild v.1, S.loc v.1.place (x v) := by
    obtain ⟨x, m, e⟩ := S.exists_prod_loc a
    refine ⟨fun v => ⟨x v, (m v).2⟩, fun v => (m v).1, ?_⟩
    rw [← S.part_univ a, part_deep d (V := .univ) (V' := {v | ¬ Wild v.1}) fun _ n => iff_of_true trivial n, e, map_prod, Finset.prod_filter]
    exact Finset.prod_congr rfl fun v _ => by by_cases h : Wild v.1 <;> simp [part_loc, h]
  have up (v : S.primes) : v.1 ∈ T.primes := primes_subset.2 l v.2
  obtain ⟨g, e⟩ : ∃ g, ∀ T : D.K.Lev, T.toCl g = ∏ v : S.primes with ¬ Wild v.1, T.toCl (x v) :=
    ⟨((Finset.univ.filter fun v : S.primes => ¬ Wild v.1).toList.map x).prod, fun T => by rw [map_list_prod, List.map_map, Finset.prod_map_toList]; rfl⟩
  refine ⟨∏ v : S.primes with ¬ Wild v.1, T.loc v.1.place (x v), Subgroup.prod_mem _ fun v h => loc_deep (S := T) ⟨v.1, up v⟩ (by simpa using h) _, g, ?_, ?_, ?_⟩ <;>
    simp only [e, map_prod] <;> refine Finset.prod_congr rfl fun v _ => ?_
  · rw [T.artin_loc (T.mem_primes.1 (up v)) (x v) (m v)]
  · rw [S.artin_loc (S.mem_primes.1 v.2) (x v) (m v)]
  · rw [chr_loc has _ v (m v), chr_loc (fun i => (has i).mono l) I ⟨v.1, up v⟩ (m v)]

theorem clKer_le_reach_ker_chr {T : D.K.Lev} (l : S ≤ T) (has : ∀ i, S.Has (χ i)) (cl : IsClosed {a | T.sum χ a = 1}) (I) : clKer D.K.G S.set ≤ reach T (chr T χ I).ker := by
  have c : Continuous (T.torusElementOfFamily I) := continuous_pi fun i => (T.part {v | i ∈ I v}).continuous
  refine CharacterFamilies.clKer_le (T := T) (closed_reach ?_) clKer_le_reach fun v t s x m => ?_
  · exact cl.preimage c
  have d : x ∈ Dec v := v.place.I_le_D m
  refine loc_reach ⟨v, t⟩ (fun w => s (w.mem S)) d ?_
  rw [MonoidHom.mem_ker, chr_loc (fun i => (has i).mono l) I ⟨v, t⟩ d]
  exact Finset.prod_eq_one fun i _ => has i x (Subgroup.mem_sInf.2 fun U h => h.2.2.2 v.place (mt S.mem_primes.2 s) m)

theorem chr_eq_prod_of_trivial {T : D.K.Lev} (l : S ≤ T) (has : ∀ i, S.Has (χ i)) (cl : IsClosed {a | T.sum χ a = 1}) {I} (one : ∀ a ∈ T.U, a ∈ deep T → chr T χ I a = 1)
    (w : T.primes) (n : ¬ Wild w.1) (m : g ∈ Dec w.1) {a} (d : a ∈ deep S) (e : S.art a = S.toCl g) :
    chr S χ (fun v => I ⟨v, primes_subset.2 l v.2⟩) a = ∏ i ∈ I w, χ i g := by
  have hT (i) := (has i).mono l
  obtain ⟨b, db, g', e', x, y⟩ := exists_raise l has I d
  have z : S.toCl (g / g') = 1 := by rw [map_div, x, e, div_self']
  have : g / g' ∈ reach T (chr T χ I).ker := clKer_le_reach_ker_chr l has cl I ((QuotientGroup.eq_one_iff (g / g')).1 z)
  obtain ⟨c, ⟨dc, k⟩, z⟩ := mem_reach.1 this
  have := one (c * b / T.loc w.1.place g) (by rw [T.mem_U, map_div, map_mul, z, ← e', T.artin_loc (T.mem_primes.1 w.2) g m, map_div, div_mul_cancel, div_self'])
    (div_mem (mul_mem dc db) (loc_deep w n g))
  rwa [map_div, map_mul, MonoidHom.mem_ker.1 k, one_mul, div_eq_one, y, chr_loc hT I w m] at this

theorem far_const (lv : D.IsLevel A.set S) (l1 : S.L1) (has : ∀ i, S.Has (χ i)) (cl : ∀ T, S ≤ T → IsClosed {a | T.sum χ a = 1})
    (ind : ∀ v : D.K.Prime, v.place ∈ A.set → ∀ (I J : Finset (Fin N)) (m : ℕ), 0 < m → (∀ g ∈ Dec v, ∏ i ∈ I, χ i (g ^ m) = ∏ i ∈ J, χ i (g ^ m)) → I = J) :
    ∀ᶠ T in far A, ∀ I, (∀ a ∈ T.U, a ∈ deep T → chr T χ I a = 1) → ∀ u v, ¬ Wild u.1 → ¬ Wild v.1 → I u = I v := by
  let Z (I J) := reach S ((S.sum χ).comp (S.torusElementOfFamily I / S.torusElementOfFamily fun _ => J)).ker
  have key (I) : ∀ᶠ T in far A, (∀ w ∈ T.primes, ¬ Wild w → ∃ J, frob w ∈ Z I J) → ∀ g, D.K.ε g = 1 → ∃ J, g ∈ Z I J := by
    by_cases! h : ∀ g, D.K.ε g = 1 → ∃ J, g ∈ Z I J
    · exact .of_forall fun _ _ => h
    have co {g g'} (e : S.toCl g' = S.toCl g) (h : ∀ J, g ∉ Z I J) (J) : g' ∉ Z I J := fun m => h J (mem_reach.2 (e ▸ mem_reach.1 m))
    obtain ⟨w, -, n, m, ev⟩ := far_frob (A := A) S (U := {g | ∀ J, g ∉ Z I J}) (by
      rw [Set.setOf_forall]
      refine isOpen_iInter_of_finite fun J => IsClosed.isOpen_compl (s := (Z I J : Set D.K.G)) (self := closed_reach ?_)
      exact (cl S le_rfl).preimage (f := ⇑(S.torusElementOfFamily I / S.torusElementOfFamily fun _ => J)) (continuous_pi fun i => (S.part {v | i ∈ I v}).continuous.div' (S.part {_v | i ∈ J}).continuous))
      (fun g m x => co (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]) m) (fun g m x k => co (by rw [map_mul, EisensteinLadder.toCl_pKer k, mul_one]) m) (h.imp fun _ => .symm)
    exact ev.mono fun T t k => (k w t fun w => n (w.mem S)).elim fun J e => (m J e).elim
  filter_upwards [eventually_all.2 key, far_ge lv, far_isLevel] with T key l ⟨lv, _⟩ I one
  have iff (w : T.primes) (n : ¬ Wild w.1) {g} (m : g ∈ Dec w.1) : D.K.ε g = 1 ∧ ∀ J, g ∈ Z (fun v => I ⟨v, primes_subset.2 l v.2⟩) J ↔ ∏ i ∈ I w, χ i g = ∏ i ∈ J, χ i g := by
    have ε : D.K.ε g = 1 := (D.mem_Γ.1 (A.split _ ((lv.mem _ (T.mem_primes.1 w.2)).resolve_left n) m)).2
    refine ⟨ε, fun J => ?_⟩
    have k {a} (d : a ∈ deep S) (e : S.art a = S.toCl g) : S.sum χ (S.torusElementOfFamily (fun v => I ⟨v, primes_subset.2 l v.2⟩) a / S.torusElementOfFamily (fun _ => J) a) = 1 ↔ ∏ i ∈ I w, χ i g = ∏ i ∈ J, χ i g := by
      rw [map_div, div_eq_one, ← Finset.prod_ite_mem_eq J]
      refine Eq.congr (chr_eq_prod_of_trivial l has (cl T l) one w n m d e) ((chr_apply ..).trans (Finset.prod_congr rfl fun i _ => ?_))
      by_cases h : i ∈ J <;> simp [h, e, S.desc_toCl (has i)]
    exact mem_reach.trans ⟨fun ⟨a, d, e⟩ => (k d.1 e).1 d.2, fun h => (exists_deep l1 ε).imp fun a x => ⟨⟨x.1, (k x.1 x.2).2 h⟩, x.2⟩⟩
  generalize (fun v : S.primes => I ⟨v, primes_subset.2 l v.2⟩) = I₀ at iff
  obtain ⟨J, -, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := fun J => (Z I₀ J).comap D.K.ε.ker.subtype) (g := fun _ => 1) (s := .univ)
    (Set.eq_univ_of_forall fun x => (key I₀ (fun w t n => ⟨_, ((iff ⟨w, t⟩ n (frob_mem w)).2 _).2 rfl⟩) x.1 x.2).elim fun J e => Set.mem_iUnion₂.2 ⟨J, Finset.mem_univ _, x, e, one_mul x⟩)
  obtain ⟨m, pos, e⟩ : ∃ m, 0 < m ∧ ∀ g, D.K.ε g = 1 → g ^ m ∈ Z I₀ J := ⟨((Z I₀ J).comap D.K.ε.ker.subtype).normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    fun g e => ((Z I₀ J).comap D.K.ε.ker.subtype).normalCore_le (Subgroup.pow_index_mem _ (⟨g, e⟩ : D.K.ε.ker))⟩
  have (w : T.primes) (n : ¬ Wild w.1) : I w = J := ind w ((lv.mem _ (T.mem_primes.1 w.2)).resolve_left n) _ _ m pos fun g d => ((iff w n (pow_mem d m)).2 J).1 (e g (iff w n d).1)
  exact fun u v a b => (this u a).trans (this v b).symm

theorem chars_of_sol {B : Type} [CommRing B] [IsCNL B] {P : Sol D.K n B} (s : IsSol S P) (hp : (p : B) ∈ maximalIdeal B) (t : P.t = 0) (m : ∀ a, P.co a ∈ maximalIdeal B) :
    ∃ χ : Fin (n + 1) → D.K.G →* Bˣ, (∀ i, S.Has (χ i)) ∧ (∀ i g, χ i g = (P.x g).y i i) ∧ (∀ T, S ≤ T → IsClosed {a | T.sum χ a = 1}) ∧
      ∀ (v : WildPrime D.K) (g : Dec v.1) i, χ i g = (P.c v g).y i i := by
  let χ (i) : D.K.G →* Bˣ := MonoidHom.toHomUnits ⟨⟨fun g => (P.x g).y i i, by simp [s.rep.one]⟩, fun g h => by simp [s.rep.mul, t, Det.triangularAlgebraMul_zero_apply_diag]⟩
  have sm (i g) : (χ i g).1 - 1 ∈ maximalIdeal B := by simpa [χ, Sol.co, ElementCoordinate.val] using m (.x g (.y i i))
  have has (i) : S.Has (χ i) := S.has_of_adic _ hp (sm i) (isCont_char_iff.1 (((s.rep.cont (.y i i)).add (.const 1)).congr fun g => by simp [χ, ElementCoordinate.val]))
    fun w a g b => Units.ext (by simp [χ, s.unr g ⟨w, a, b⟩])
  refine ⟨χ, has, fun _ _ => rfl, fun T l => isClosed_of_closure_subset fun a c => ?_, fun v g i => ?_⟩
  · refine Units.ext (sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal B) _ fun k => ?_))
    obtain ⟨U, h⟩ := Iwasawa.AdicCont.of_sub_one_mem hp (Fld.Lev.sum_sub_one_mem (fun i => (has i).mono l) sm) k
    obtain ⟨b, u, (e : T.sum χ b = 1)⟩ := mem_closure_iff.1 c ((a / ·) ⁻¹' U) (U.isOpen.preimage (by fun_prop)) (by simp)
    simpa [SModEq.zero, e] using h _ u
  have u : IsUnit ((P.j v).y i i) := by simpa [Sol.co, ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (m (.j v (.y i i))))
  have := congrArg (·.y i i) (s.frame v g)
  simp only [groupMul_y_eq_algebraMul, t, Det.triangularAlgebraMul_zero_apply_diag] at this
  exact u.mul_right_cancel (this.trans (mul_comm ..))

variable {𝔰 : Ideal (𝒰 O D.K n)}
theorem exists_chars (q : 𝔰.IsPrime) (s : sols O n S ≤ 𝔰) (hp : (p : 𝒰 O D.K n) ∈ 𝔰) (t : ∀ j, (uS O D.K n).t j ∈ 𝔰) :
    ∃ χ : Fin (n + 1) → D.K.G →* (𝒰 O D.K n ⧸ 𝔰)ˣ, (∀ i, S.Has (χ i)) ∧ (∀ i g, χ i g = Ideal.Quotient.mk 𝔰 (((uS O D.K n).x g).y i i)) ∧
      (∀ T, S ≤ T → IsClosed {a | T.sum χ a = 1}) ∧ ∀ (v : WildPrime D.K) (g : Dec v.1) i, χ i g = Ideal.Quotient.mk 𝔰 (((uS O D.K n).c v g).y i i) := by
  have := Smo.isCompleteNoetherianLocal_quotient_of_le s le_rfl q
  have lo := Summands₂.mk_local q.1
  refine chars_of_sol ((sols_le_ker (Ideal.Quotient.mkₐ O 𝔰)).1 fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (s m)) ?_ (funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (t j)) fun a => ?_
  · rw [← map_natCast (Ideal.Quotient.mk 𝔰), Ideal.Quotient.eq_zero_iff_mem.2 hp]; exact zero_mem _
  · have := mt (lo.1 _) (Summands₂.universalSolution_coord_mem a)
    rcases a with ((_ | _) | _ | ⟨_, _, _ | _⟩) | ⟨_, _ | _⟩ | _ | ⟨_, _ | _⟩ <;> simpa [Sol.co, Loc.co, Par.co, ElementCoordinate.val, Matrix.one_apply] using this

theorem diagChr_eq {χ : Fin (n + 1) → D.K.G →* (𝒰 O D.K n ⧸ 𝔰)ˣ} (has : ∀ i, S.Has (χ i)) (e : ∀ i g, χ i g = Ideal.Quotient.mk 𝔰 (((uS O D.K n).x g).y i i)) (a) :
    diagChr S 𝔰 a = S.sum χ a := by
  rw [diagChr, map_prod, Fld.Lev.sum, MonoidHom.finset_prod_apply, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [← e, ← S.desc_toCl (has i), S.toCl_out]; rfl

theorem wild_of_V {v : D.K.Prime} : v.place ∈ D.V → Wild v := fun ⟨g, _, e⟩ => show v.place ∈ pPlaces p from e ▸ D.B.place_mem g

theorem exists_off (g : D.K.G) : ∃ v ∉ DistinguishedWildPrimes D, ∃ g' : Dec v.1, D.K.ε g' = D.K.ε g := by
  obtain ⟨x, v, s, e⟩ : ∃ x, ∃ v : D.K.Prime, D.sgn x = -1 ∧ v.place = D.B.place x := by
    obtain ⟨x, e⟩ := D.sgn_onto (-1)
    exact ⟨x * (D.K.mover (D.B.place x))⁻¹, D.K.prime (D.B.place x), by rw [map_mul, map_inv, e, D.sgn_F _ (D.K_le_F (D.K.mover_mem _)), inv_one, mul_one], by
      rw [← D.K.mover_smul, D.B.place_mul, inv_inv]⟩
  obtain ⟨t, m, ε⟩ := (D.eps_loc x _).1 (D.K_mu g g.2)
  exact ⟨⟨v, show v.place ∈ pPlaces p from e ▸ D.B.place_mem x⟩, fun (h : v.place ∈ D.wildPlacesOfSign 1) => by rw [e, D.place_mem_oct_iff_sgn_eq, s] at h; exact absurd h (by decide),
    ⟨⟨_, D.dec_mem_K x m⟩, show D.B.dec x t ∈ v.place.D from e ▸ D.B.mem_D.2 ⟨t, rfl⟩⟩, ε⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
