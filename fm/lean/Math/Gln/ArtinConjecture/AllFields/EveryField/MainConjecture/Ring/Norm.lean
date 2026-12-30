import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.RingDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.BoundaryRing₂
open ArtinSoluble Iwasawa Function
variable {p : ℕ} {A B G H Q : Type} [CommRing A] [CommRing B] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
  {s t u : Set G} {θ θ' a : Iwasawa A G} {U V : OpenSubgroup G}

theorem hit (F : MonoidAlgebra A Q → B) (add : ∀ x y, F (x + y) = F x + F y) (y) (h : F y ≠ 0) : ∃ q a, y.coeff q ≠ 0 ∧ F (.single q a) ≠ 0 := by
  change AddMonoidHom.mk' F add y ≠ 0 at h
  rw [← y.sum_coeff_single, map_finsuppSum] at h
  obtain ⟨q, m, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨q, _, Finsupp.mem_support_iff.1 m, e⟩
theorem single_ne {q r : Q} {a : A} (h : (MonoidAlgebra.single q a).coeff r ≠ 0) : q = r := by_contra fun n => h (by simp [n])

theorem supp_of (W : OpenSubgroup G) (h : ∀ V ≤ W, ∀ g : G, (proj V θ).coeff g ≠ 0 → g ∈ s) : Supp s θ := fun U q n => by
  rw [← transition_proj (inf_le_left (b := W))] at n
  obtain ⟨g, a, m, e⟩ := hit (fun y => (transition A (inf_le_left (b := W)) y).coeff q) (by simp) _ n
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨g, h _ inf_le_right g m, single_ne (by rwa [transition_single] at e)⟩
theorem supp_univ : Supp .univ θ := supp_of ⊤ (by simp)
theorem supp_mono (h : Supp s θ) (l : s ⊆ t) : Supp t θ := fun U q n => (h U q n).imp fun _ => .imp_left (l ·)
variable (A) in
def supportedMeasures (s : Set G) : Submodule A (Iwasawa A G) where
  carrier := {θ | Supp s θ}
  zero_mem' := by simp [Supp]
  add_mem' {x y} a b U q n := (eq_or_ne _ 0).elim (fun z : (proj U x).coeff q = 0 => b U q (by simpa [z] using n)) (a U q)
  smul_mem' c x a U q n := a U q fun z => n (by simp [z])
theorem supp_alg (c : A) (h : 1 ∈ s) : Supp s (algebraMap A (Iwasawa A G) c) := fun U _ n => ⟨1, h, single_ne (by rwa [proj_algebraMap] at n)⟩
theorem supp_mul (h : Supp s θ) (k : Supp t θ') (l : ∀ a ∈ s, ∀ b ∈ t, a * b ∈ u) : Supp u (θ * θ') := fun U q n => by
  obtain ⟨g, a, m, e⟩ := hit (fun y => (y * proj U θ').coeff q) (by simp [add_mul]) (proj U θ) n
  obtain ⟨g', b, m', e'⟩ := hit (fun y => (MonoidAlgebra.single g a * y).coeff q) (by simp [mul_add]) _ e
  obtain ⟨g, i, rfl⟩ := h U g m
  obtain ⟨g', j, rfl⟩ := k U g' m'
  exact ⟨_, l g i g' j, single_ne (by rwa [MonoidAlgebra.single_mul_single] at e')⟩
theorem supp_push (h : Supp s θ) (φ : G →ₜ* H) {t} (l : Set.MapsTo φ s t) : Supp t (push A φ θ) := fun V q n => by
  obtain ⟨U, le⟩ := exists_level φ V
  rw [proj_push φ U V le] at n
  obtain ⟨g, a, m, e⟩ := hit (fun y => (levelMap A φ U V le y).coeff q) (by simp) _ n
  obtain ⟨g, i, rfl⟩ := h U g m
  exact ⟨_, l i, single_ne (by rwa [levelMap_single] at e)⟩
theorem supp_map (h : Supp s θ) (f : A →+* B) : Supp s (mapCoeff G f θ) := fun U q n => h U q fun z => n (by rw [coeff_proj_mapCoeff, z, map_zero])

def Sat (U : OpenSubgroup G) (s : Set G) : Prop := ∀ a b : G, (a : G ⧸ U.toSubgroup) = b → a ∈ s → b ∈ s
theorem Sat.mono (h : Sat U s) (l : V ≤ U) : Sat V s := fun a b e => h a b (QuotientGroup.eq.2 (l (QuotientGroup.eq.1 e)))
theorem Sat.zero (h : Sat U s) (k : Supp s θ) {g : G} (n : g ∉ s) : (proj U θ).coeff g = 0 := by_contra fun z => let ⟨_, a, b⟩ := k U g z; n (h _ _ b a)
def res (s : Set G) : Level A U →+ Level A U := .mk' (fun y => .ofCoeff (y.coeff.filter (·.out ∈ s))) fun _ _ => by ext; simp
theorem Sat.coeff (h : Sat U s) (y : Level A U) (g : G) : (res s y).coeff g = if g ∈ s then y.coeff g else 0 :=
  if_congr ⟨h _ _ (QuotientGroup.out_eq' _), h _ _ (QuotientGroup.out_eq' _).symm⟩ rfl rfl
theorem Sat.single (h : Sat U s) (g : G) (a : A) : res s (.single (g : G ⧸ U.toSubgroup) a) = .single (g : G ⧸ U.toSubgroup) (if g ∈ s then a else 0) := by
  ext q
  obtain rfl | n := eq_or_ne (g : G ⧸ U.toSubgroup) q
  · simp [h.coeff]
  · obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q; simp [h.coeff, n]
theorem ext_le (U : OpenSubgroup G) (h : ∀ V ≤ U, proj V θ = proj V θ') : θ = θ' := Iwasawa.ext fun V => by
  rw [← transition_proj (inf_le_left (b := U)), h _ inf_le_right, transition_proj]
theorem Sat.iff (h : Sat U s) : Supp s a ∧ Supp sᶜ (θ - a) ↔ ∀ V ≤ U, proj V a = res s (proj V θ) := by
  refine ⟨fun k V l => ?_, fun k => ⟨supp_of U fun V l g => ?_, supp_of U fun V l g n m => n ?_⟩⟩
  · ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [(h.mono l).coeff]; split_ifs with m
    · symm; simpa [sub_eq_zero] using Sat.zero (U := V) (s := sᶜ) (fun a b e => mt (h.mono l b a e.symm)) k.2 (not_not.2 m)
    · exact (h.mono l).zero k.1 m
  · simp +contextual [k V l, (h.mono l).coeff]
  · simp [k V l, (h.mono l).coeff, m]
theorem Sat.spec (h : Sat U s) (θ : Iwasawa A G) : Supp s (part s θ) ∧ Supp sᶜ (θ - part s θ) := by
  have k {V W} (l : W ≤ V) (l' : V ≤ U) : transition A l (res s (proj W θ)) = res s (proj V θ) := by
    rw [← transition_proj l]
    induction proj W θ using Level.induction with
    | single g a => simp only [(h.mono l').single, (h.mono (l.trans l')).single, transition_single]
    | add x y a b => simp only [map_add, a, b]
  refine Classical.epsilon_spec (p := fun a => Supp s a ∧ Supp sᶜ (θ - a))
    ⟨.mk (fun V => transition A inf_le_left (res s (proj (V ⊓ U) θ))) fun V W l => ?_, h.iff.2 fun V l => k inf_le_left l⟩
  rw [← k (inf_le_inf_right U l) inf_le_right]
  obtain ⟨x, e⟩ := proj_surjective _ (res s (proj (V ⊓ U) θ))
  simp only [← e, transition_proj]
theorem Sat.proj (h : Sat U s) (θ : Iwasawa A G) : proj U (part s θ) = res s (proj U θ) := h.iff.1 (h.spec θ) U le_rfl
theorem Sat.part_eq (h : Sat U s) : part s θ = a ↔ Supp s a ∧ Supp sᶜ (θ - a) :=
  ⟨(· ▸ h.spec θ), fun k => ext_le U fun V l => ((h.mono l).proj θ).trans (h.iff.1 k V l).symm⟩

theorem sat (q : G ⧸ U.toSubgroup) : Sat U {g | (g : G ⧸ U.toSubgroup) = q} := fun _ _ e => e.symm.trans
def pt (U : OpenSubgroup G) (θ : Iwasawa A G) (q : G ⧸ U.toSubgroup) := part {g : G | (g : G ⧸ U.toSubgroup) = q} θ
theorem exists_pt (A : Type) [CommRing A] (l : V ≤ U) : ∃ P : G ⧸ U.toSubgroup → Level A V →+ Level A V, (∀ θ q, proj V (pt U θ q) = P q (proj V θ)) ∧
    ∀ q (g : G) a, P q (.single g a) = if (g : G ⧸ U.toSubgroup) = q then .single g a else 0 :=
  ⟨_, fun θ q => ((sat q).mono l).proj θ, fun q g a => by rw [((sat q).mono l).single]; by_cases e : (g : G ⧸ U.toSubgroup) = q <;> simp [e]⟩

section
variable [CommGroup Q] [Fintype Q]
def gd (c : Q → A) : A := (Matrix.of fun a b => c (a / b)).det
theorem map_groupDeterminant {F : Type} [FunLike F A B] [RingHomClass F A B] (f : F) (c : Q → A) : f (gd c) = gd fun q => f (c q) := RingHom.map_det (f : A →+* B) _
theorem groupDeterminant_eq_norm (c : Q → A) : gd c = Algebra.norm A (∑ q, MonoidAlgebra.single q (c q)) := by
  rw [Algebra.norm_eq_matrix_det (MonoidAlgebra.basis Q A), gd]
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  rw [Algebra.leftMulMatrix_eq_repr_mul, MonoidAlgebra.basis_apply]
  change _ = MonoidAlgebra.coeff (_ * _) a
  simp [Finsupp.single_apply, div_eq_mul_inv]
theorem prime_dvd_groupDeterminant_sub_pow [Fact p.Prime] {k} (h : ∀ q : Q, q ^ p ^ k = 1) (c : Q → A) : (p : A) ∣ gd c - (∑ q, c q) ^ Fintype.card Q := by
  have key (B : Type) [CommRing B] [IsDomain B] [CharP B p] (c : Q → B) : gd c = (∑ q, c q) ^ Fintype.card Q := by
    have : CharP (MonoidAlgebra B Q) p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective B _) p
    refine iterateFrobenius_inj B p k ?_
    rw [iterateFrobenius_def, groupDeterminant_eq_norm, ← map_pow, map_pow (iterateFrobenius ..), ← Algebra.norm_algebraMap_of_basis (MonoidAlgebra.basis Q B), sum_pow_char_pow, map_sum (iterateFrobenius ..)]
    simp [h, iterateFrobenius_def]
  have := (MvPolynomial.C_dvd_iff_zmod p (gd (.X (σ := Q)) - (∑ q, .X q) ^ Fintype.card Q)).2 (by rw [map_sub, map_groupDeterminant, key]; simp)
  simpa [map_groupDeterminant] using map_dvd (MvPolynomial.aeval c) this
theorem dedekind [IsDomain A] (ξ : Q → Q →* A) (inj : Injective ξ) (c : Q → A) : gd c = ∏ i, ∑ q, ξ i q * c q := by
  have : (Matrix.of fun i a => ξ i a).det ≠ 0 := fun z => by
    obtain ⟨v, n, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
    exact n (funext (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom Q A).comp ξ inj) v ((Matrix.vecMul_eq_sum ..).symm.trans e)))
  refine mul_left_cancel₀ this ?_
  rw [gd, ← Matrix.det_mul, mul_comm (Matrix.det _), ← Matrix.det_mul_column]
  congr; ext i b
  rw [Matrix.mul_apply, ← Equiv.sum_comp (.mulRight b)]
  simp [Finset.sum_mul, mul_right_comm _ (ξ i b)]
end

variable [hG : IsFiniteZpModule p G] [IsFiniteZpModule p H]
include hG
open scoped Integral Remainder
omit [IsFiniteZpModule p H] in
theorem exists_sat (h : IsClopen s) : ∃ U, Sat U s := (Integral.exists_inv (.charFn ℤ h)).imp fun _ k a b e m =>
  (LocallyConstant.charFn_eq_one ℤ b h).1 ((k a b e).symm.trans ((LocallyConstant.charFn_eq_one ℤ a h).2 m))
theorem suppRange [PComplete p A] (φ : H →ₜ* G) : Supp (Set.range φ) θ ↔ ∃ b, push A φ b = θ := by
  refine ⟨fun h => ?_, fun ⟨b, e⟩ => e ▸ supp_push supp_univ φ (Set.mapsTo_range ..)⟩
  obtain ⟨μ, hμ⟩ := Kernel.exact_mod_p (IsFiniteZpModule.prime G) (LocallyConstant.comapAddMonoidHom (Z := ℤ) φ.toContinuousMap)
    (fun ψ z e => ⟨ψ.map (· / (p : ℤ)), by
      ext k
      have e : ψ (φ k) = p * z k := DFunLike.congr_fun e k
      change ψ (φ k) - p * (ψ (φ k) / p) = 0
      rw [← Int.emod_def, e]; simp⟩) (integral θ) fun ψ e => by_contra fun n => by
      obtain ⟨V, hV⟩ := Integral.exists_inv ψ
      rw [integral_eq hV] at n
      obtain ⟨q, a, m, z⟩ := hit _ (map_add _) _ n
      obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := h V q m
      exact z (by rw [Integral.lev_single hV, show ψ (φ k) = 0 from DFunLike.congr_fun e k]; simp)
  obtain ⟨x, rfl⟩ := integral_bijective.2 μ
  refine ⟨x, integral_bijective.1 (AddMonoidHom.ext fun ψ => ?_)⟩
  obtain ⟨V, hV⟩ := Integral.exists_inv ψ
  obtain ⟨U, hU⟩ := exists_level φ V
  have hI : Integral.Inv U (LocallyConstant.comapAddMonoidHom φ.toContinuousMap ψ) := fun a b e =>
    hV (φ a) (φ b) (QuotientGroup.eq.2 (by simpa using hU _ (QuotientGroup.eq.1 e)))
  rw [hμ, integral_eq hV, integral_eq hI, proj_push φ U V hU]
  induction proj U x using Level.induction with
  | single g a => rw [levelMap_single, Integral.lev_single hV, Integral.lev_single hI]; rfl
  | add x y a b => simp only [map_add, a, b]

variable (U θ θ')
theorem measureNorm_eq_groupDeterminant_parts : nm U θ = gd (pt U θ) := by unfold nm gd pt; congr!
theorem sum_pt : ∑ q, pt U θ q = θ := ext_le U fun V l => by
  obtain ⟨P, a, b⟩ := exists_pt A l
  simp only [map_sum, a]
  induction proj V θ using Level.induction <;> simp [Finset.sum_add_distrib, *]
theorem measureNorm_mul : nm U (θ * θ') = nm U θ * nm U θ' := by
  simp only [measureNorm_eq_groupDeterminant_parts, gd]
  let _ := Classical.decEq (G ⧸ U.toSubgroup)
  refine .trans (congrArg _ (Matrix.ext fun i j => ext_le U fun V l => ?_)) (Matrix.det_mul _ _)
  obtain ⟨P, a, b⟩ := exists_pt A l
  simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, a]
  induction proj V θ using Level.induction with
  | add x y a b => simp only [add_mul, map_add, Finset.sum_add_distrib, a, b]
  | single g x => induction proj V θ' using Level.induction with
    | add x y a b => simp only [mul_add, map_add, Finset.sum_add_distrib, a, b]
    | single h y => rw [MonoidAlgebra.single_mul_single, ← QuotientGroup.mk_mul, b]; simp [b, eq_div_iff_mul_eq', mul_assoc]
theorem measureNorm_eq_pow_of_supp (h : Supp U θ) : nm U θ = θ ^ U.index := by
  have (q : G ⧸ U.toSubgroup) : pt U θ q = if q = 1 then θ else 0 := (sat q).part_eq.2 <| by
    split_ifs with e
    · rw [sub_self, e]; exact ⟨supp_mono h fun g => (QuotientGroup.eq_one_iff g).2, (supportedMeasures A _).zero_mem⟩
    · rw [sub_zero]; exact ⟨(supportedMeasures A _).zero_mem, supp_mono h fun g m k => e (k.symm.trans ((QuotientGroup.eq_one_iff g).2 m))⟩
  rw [measureNorm_eq_groupDeterminant_parts, groupDeterminant_eq_norm, Fintype.sum_eq_single 1 (by simp +contextual [this]), this, if_pos rfl, Subgroup.index, Nat.card_eq_fintype_card]
  exact Algebra.norm_algebraMap_of_basis (MonoidAlgebra.basis _ _) θ
theorem supp_measureNorm : Supp U (nm U θ) := by
  have (f : G ⧸ U.toSubgroup → G ⧸ U.toSubgroup) (T : Finset _) : Supp {g : G | ↑g = ∏ i ∈ T, f i} (∏ i ∈ T, pt U θ (f i)) := by
    induction T using Finset.induction with
    | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact map_one (algebraMap A (Iwasawa A G)) ▸ supp_alg 1 rfl
    | insert i T n ih => rw [Finset.prod_insert n, Finset.prod_insert n]; exact supp_mul ((sat _).spec θ).1 ih (by simp +contextual)
  rw [nm, Matrix.det_apply]
  exact (supportedMeasures A _).sum_mem fun σ _ => (supportedMeasures A _).smul_of_tower_mem _ (supp_mono (this (fun i => σ i / i) _) fun g m =>
    (QuotientGroup.eq_one_iff g).1 (m.trans (by rw [Finset.prod_div_distrib, div_eq_one]; exact Equiv.prod_comp σ id)))
theorem prime_dvd_measureNorm_sub_pow [Fact p.Prime] : (p : Iwasawa A G) ∣ nm U θ - θ ^ U.index := by
  obtain ⟨k, h⟩ := IsFiniteZpModule.exists_pow_mem U
  have := prime_dvd_groupDeterminant_sub_pow (p := p) (k := k) (QuotientGroup.mk_surjective.forall.2 fun g => (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2 (h g)) (pt U θ)
  rwa [sum_pt, ← measureNorm_eq_groupDeterminant_parts, ← Nat.card_eq_fintype_card] at this
theorem mapCoeff_measureNorm (f : A →+* B) : mapCoeff G f (nm U θ) = nm U (mapCoeff G f θ) := by
  rw [measureNorm_eq_groupDeterminant_parts, measureNorm_eq_groupDeterminant_parts, map_groupDeterminant]
  exact congrArg _ (funext fun q => ((sat q).part_eq.2 (by rw [← map_sub]; exact ((sat q).spec θ).imp (supp_map · f) (supp_map · f))).symm)
theorem push_measureNorm {φ : H →ₜ* G} (h : Surjective φ) (θ) : push A φ (nm (U.comap φ.toMonoidHom φ.continuous) θ) = nm U (push A φ θ) := by
  obtain ⟨e, he⟩ : ∃ e : H ⧸ (U.comap φ.toMonoidHom φ.continuous).toSubgroup ≃* G ⧸ U.toSubgroup, ∀ g : H, (φ g : G ⧸ U.toSubgroup) = e g :=
    ⟨QuotientGroup.liftEquiv _ (φ := (QuotientGroup.mk' _).comp φ.toMonoidHom) (QuotientGroup.mk_surjective.comp h) (by ext; simp), fun _ => rfl⟩
  generalize U.comap φ.toMonoidHom φ.continuous = V at e he ⊢
  have (q : H ⧸ V.toSubgroup) : pt U (push A φ θ) (e q) = push A φ (pt V θ q) := (sat _).part_eq.2 <| by
    rw [← map_sub]; exact ((sat q).spec θ).imp (supp_push · φ fun g => by simp [he]) (supp_push · φ fun g => by simp [he])
  rw [nm, nm, AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.toEquiv]
  exact congrArg _ (Matrix.ext fun i j => (map_div e i j ▸ this (i / j)).symm)
theorem evalLevel_measureNorm {I : Type} [IsDomain B] [Fintype I] (f : A →+* B) {χ : G →* Bˣ} (hχ) {ξ : I → G →* Bˣ}
    (inj : Injective ξ) (ker : ∀ i, ∀ g ∈ U, ξ i g = 1) (card : Fintype.card I = U.index) (h : ∀ i, ∀ g ∈ V, (χ * ξ i) g = 1) :
    evalLevel f χ V hχ (proj V (nm U θ)) = ∏ i, evalLevel f (χ * ξ i) V (h i) (proj V θ) := by
  have e := (Fintype.equivOfCardEq (card.trans (Nat.card_eq_fintype_card (α := G ⧸ U.toSubgroup)))).symm
  rw [evalLevel_proj f χ V (V ⊓ U) hχ fun g m => hχ g m.1, measureNorm_eq_groupDeterminant_parts, map_groupDeterminant, map_groupDeterminant, ← e.prod_comp,
    dedekind (fun i => (Units.coeHom B).comp (QuotientGroup.lift U.toSubgroup (ξ (e i)) (ker _))) fun i j k =>
      e.injective (inj (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun k (g : G ⧸ U.toSubgroup))))]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨P, a, b⟩ := exists_pt A (inf_le_right : V ⊓ U ≤ U)
  rw [evalLevel_proj f _ V (V ⊓ U) (h _) fun g m => h _ g m.1]
  simp only [a]
  induction proj (V ⊓ U) θ using Level.induction with
  | add x y a b => simp only [mul_add, map_add, Finset.sum_add_distrib, a, b]
  | single g x =>
    rw [Fintype.sum_eq_single (g : G ⧸ U.toSubgroup) fun q n => by rw [b, if_neg n.symm, map_zero, mul_zero], b, if_pos rfl, evalLevel_single, evalLevel_single, mul_comm, mul_assoc]; rfl

end ArtinAllFields.EF.MC.BoundaryRing₂
