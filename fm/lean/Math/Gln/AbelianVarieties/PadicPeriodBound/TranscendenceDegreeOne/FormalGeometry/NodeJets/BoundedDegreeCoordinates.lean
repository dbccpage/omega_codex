import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.DigitMatrices
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.TorsionPoints.CoordinateBounds

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG Rc JetModuleSystems.Vl MvPolynomial
open MumfordTateTateForms.AW (Fil FD)
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {O S V β W : Type} [CommRing O] [CommRing S] [Fintype β] (y : MvPolynomial V O →+* S) (fr : β → S)
def CoordinatesOfDegreeLE (d : ℕ) : AddSubgroup S where
  carrier := {f | ∃ θ : Matrix β β (MvPolynomial V O), (∀ a b, (θ a b).totalDegree ≤ d) ∧ ∀ x, f * fr x = ∑ x', y (θ x' x) * fr x'}
  add_mem' := fun ⟨θ, a, b⟩ ⟨θ', a', b'⟩ => ⟨θ + θ', fun _ _ => (totalDegree_add _ _).trans (max_le (a _ _) (a' _ _)), fun x => by
    simp [add_mul, b, b', Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := fun ⟨θ, a, b⟩ => ⟨-θ, by simpa using a, fun x => by simp [b]⟩
theorem mem_boundedDegree_totalDegree (P : MvPolynomial V O) : y P ∈ CoordinatesOfDegreeLE y fr P.totalDegree := ⟨diagonal fun _ => P, fun a b => by rw [diagonal_apply]; split_ifs <;> simp, fun x => by
  simp [diagonal_apply, apply_ite y]⟩
theorem filtration_boundedDegree : Fil (CoordinatesOfDegreeLE y fr) := ⟨fun _ _ h _ ⟨θ, a, b⟩ => ⟨θ, fun _ _ => (a _ _).trans h, b⟩, by simpa using mem_boundedDegree_totalDegree y fr 1, fun _ _ f ⟨θ, a, b⟩ f' ⟨θ', a', b'⟩ =>
  ⟨θ * θ', fun _ _ => totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (add_le_add (a _ _) (a' _ _)), fun x => by
    rw [mul_assoc, b', Finset.mul_sum]
    simp only [mul_left_comm f, b, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩⟩
theorem fil_ev {d : ℕ → AddSubgroup S} (F : Fil d) (κ : O →+* S) (z : W → S) {B : S} {C D : ℕ} (a : ∀ r, κ r ∈ d 0) (b : B ∈ d C) (h : ∀ w, B * z w ∈ d C)
    (P : MvPolynomial W O) (l : P.totalDegree ≤ D) : B ^ D * P.eval₂ κ z ∈ d (D * C) := by
  rw [eval₂_eq, Finset.mul_sum]
  refine sum_mem fun m o => ?_
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ((le_totalDegree o).trans l)
  have := F.2.2 _ _ _ (a (P.coeff m)) _ (F.2.2 _ _ _ (F.prod m.support fun i _ => F.pow (h i) (m i)) _ (F.pow b s))
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, zero_add, ← add_mul] at this
  rw [Finsupp.sum]
  convert this using 1
  ring
def renameRingHom (f : V → W) : MvPolynomial V O →+* MvPolynomial W O := (rename f).toRingHom
theorem totalDegree_renameRingHom_le (f : V → W) (P : MvPolynomial V O) : (renameRingHom f P).totalDegree ≤ P.totalDegree := totalDegree_rename_le _ _
theorem eval2Hom_renameRingHom_eq (κ : O →+* S) (z : W → S) (f : V → W) (φ : MvPolynomial V O →+* S) (a : ∀ r, κ r = φ (C r)) (b : ∀ i, z (f i) = φ (X i)) (P) :
    eval₂Hom κ z (renameRingHom f P) = φ P := DFunLike.congr_fun (show (eval₂Hom κ z).comp (renameRingHom f) = φ from ringHom_ext (by simpa [renameRingHom] using a) (by simpa [renameRingHom] using b)) P
theorem hom_ev {S' : Type} [CommRing S'] (κ : O →+* S) (z : W → S) (φ : S →+* S') (κ' : O →+* S') (z' : W → S') (a : ∀ r, κ' r = φ (κ r)) (b : ∀ i, z' i = φ (z i)) (P) :
    eval₂ κ' z' P = φ (eval₂Hom κ z P) := by rw [show κ' = φ.comp κ from RingHom.ext a, show z' = φ ∘ z from funext b, ← eval₂_comp_left]; rfl
theorem C_mem_boundedDegree_zero (r : O) : y (C r) ∈ CoordinatesOfDegreeLE y fr 0 := by simpa using mem_boundedDegree_totalDegree y fr (C r)
theorem X_mem_boundedDegree_one [Nontrivial O] (u) : y (X u) ∈ CoordinatesOfDegreeLE y fr 1 := by simpa using mem_boundedDegree_totalDegree y fr (X u)
theorem totalDegree_mul_X_le [Nontrivial O] (P : MvPolynomial V O) (u) : (P * X u).totalDegree ≤ P.totalDegree + 1 := (totalDegree_mul _ _).trans (by rw [totalDegree_X])
theorem dn_fil (ev : MvPolynomial W O →+* S) {B : S} {C : ℕ} {D} (e : ev D = B) (l : D.totalDegree ≤ C) :
    ∃ d : ℕ → AddSubgroup S, Fil d ∧ ∀ m, (d m : Set S) = {f | ∃ P : MvPolynomial W O, P.totalDegree ≤ C * m ∧ B ^ m * f = ev P} :=
  ⟨fun m => ⟨⟨⟨{f | ∃ P : MvPolynomial W O, P.totalDegree ≤ C * m ∧ B ^ m * f = ev P}, fun ⟨P, a, b⟩ ⟨P', a', b'⟩ => ⟨P + P', (totalDegree_add _ _).trans (max_le a a'), by rw [mul_add, b, b', map_add]⟩⟩, 0, by simp, by simp⟩,
    fun ⟨P, a, b⟩ => ⟨-P, by simpa using a, by rw [mul_neg, b, map_neg]⟩⟩, ⟨monotone_nat_of_le_succ fun _ _ ⟨P, a, b⟩ => ⟨P * D, (totalDegree_mul _ _).trans (add_le_add a l), by
      rw [map_mul, ← b, e]; ring⟩, ⟨1, by simp, by simp⟩, fun _ _ _ ⟨P, a, b⟩ _ ⟨P', a', b'⟩ => ⟨P * P', (totalDegree_mul _ _).trans ((add_le_add a a').trans_eq (mul_add ..).symm), by
      rw [map_mul, ← b, ← b']; ring⟩⟩, fun _ => rfl⟩
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
theorem bd_int (h : Std Φ K l) : ∃ D : MvPolynomial (Fin n) (𝓞 K), D.totalDegree < cc Φ ∧ ∀ τ : Φ.T, bd Φ τ = aeval (Φ.y τ) (D.map (algebraMap _ K)) := by
  let f : IntegersAwayFrom₂ K₀ Φ.b →+* K := (IntegersAwayFrom₂ K₀ Φ.b).subtype.codRestrict K fun x => h.le (mem_field_of_mem_localizedIntegers₂ x.2)
  obtain ⟨D, e, d, -⟩ := MumfordTateTateForms.LU.exists_ringOfIntegers_lift_coeff_le (C ((Φ.b : K) ^ cc Φ) * Φ.d.map f) fun μ => by
    rw [coeff_C_mul, coeff_map]; simpa [f] using ((cc_spec h).2 μ).2
  refine ⟨D, d.trans_lt ((totalDegree_mul _ _).trans_lt ?_), fun τ => ?_⟩
  · rw [totalDegree_C, zero_add]
    exact (Finset.sup_mono (support_map_subset _ _)).trans_lt (cc_spec h).1
  · rw [e, map_mul, aeval_C, aeval_def, eval₂_map, map_pow, map_natCast]; rfl
theorem far_ne {a : 𝓞 K} (h : a ≠ 0) : ∃ N : ℕ, ∀ v : Plc K, N < v.p.1 → v.ρ a ≠ 0 := ⟨Ideal.absNorm (Ideal.span {a}), fun v o z => by
  have m := (Ideal.span_singleton_le_iff_mem v.I).2 (Ideal.Quotient.eq_zero_iff_mem.1 z) (Ideal.absNorm_mem _)
  obtain ⟨s, t, e⟩ := Nat.Coprime.cast (R := 𝓞 K) (Nat.coprime_of_lt_prime (mt Ideal.absNorm_eq_zero_iff.1 (by simpa using h)) o v.p.2)
  exact v.max.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (v.I.mul_mem_left _ (by first | exact m | exact v.mem)) (v.I.mul_mem_left _ (by first | exact m | exact v.mem))))⟩
attribute [local irreducible] bd
namespace Cx
variable (c : Cx A Φ K l k δ Ax) (j : ℕ)
abbrev mapIntegerCoefficients (c : Cx A Φ K l k δ Ax) : MvPolynomial c.V (𝓞 K) →+* MvPolynomial c.V K := MvPolynomial.map (algebraMap _ K)
theorem fr_em (a) : c.cov.fr j a = c.emM j (c.bS j ^ (c.C₀ * c.ν j ^ 2 + c.C₀) * (c.fr j).b (c.eβ j a).1 * c.aS j ^ ((c.eβ j a).2 : ℕ)) :=
  (((c.iso_eq j).2 (c.inM j _)).2.2 a rfl).symm
def yO : MvPolynomial c.V (𝓞 K) →+* c.cov.S j := (c.cov.y j).comp c.mapIntegerCoefficients
def eO : MvPolynomial (Option c.V) (𝓞 K) →+* c.cov.S j :=
  eval₂Hom ((c.cov.y j).comp (C.comp (algebraMap _ K))) (·.elim (c.em j fun τ => Φ.a τ) fun u => c.cov.y j (.X u))
theorem integralCoordinate_C (r) : c.cov.y j (C (algebraMap _ K r)) = c.yO j (C r) := congrArg (c.cov.y j) (map_C _ r).symm
theorem integralCoordinate_X (u) : c.cov.y j (.X u) = c.yO j (.X u) := congrArg (c.cov.y j) (map_X _ u).symm
theorem integralEval_rename_some (P) : c.eO j (renameRingHom some P) = c.yO j P := by
  rw [eO]; refine eval2Hom_renameRingHom_eq _ _ _ _ ?_ ?_ P; exacts [c.integralCoordinate_C j, c.integralCoordinate_X j]
theorem exists_eq_integralCoordinate_rename (P : MvPolynomial (Fin n) (𝓞 K)) : ∃ q : TowerFunctionSubring (c.X j), (∀ τ, q.1 τ = aeval (Φ.y τ) (P.map (algebraMap _ K))) ∧ c.isC j q = c.yO j (renameRingHom (W := c.V) Sum.inl P) :=
  exists_lift_renameInlRingHom (W := Ax) (algebraMap _ K) (fun τ : Φ.T => Φ.y τ) (c.isC j) (c.cov.y j) (fun r => ⟨_, rfl, c.isC_C j r⟩) (fun i => ⟨_, rfl, c.embedHom_coord_eq_X j i⟩) P
theorem em_sk (q : TowerFunctionSubring (c.X j)) : c.em j q.1 = c.isC j q := dif_pos q.2
theorem integralCoordinate_rename_eq_embed {P : MvPolynomial (Fin n) (𝓞 K)} {f : BaseFunction Φ} (h : ∀ τ : Φ.T, f τ = aeval (Φ.y τ) (P.map (algebraMap _ K))) : c.yO j (renameRingHom (W := c.V) Sum.inl P) = c.em j f :=
  (c.exists_eq_integralCoordinate_rename j P).elim fun q a => a.2.symm.trans ((c.em_sk j q).symm.trans (congrArg (c.em j) (funext fun τ => by rw [a.1, h])))
theorem em_a : (c.em j fun τ => Φ.a τ) = c.emM j (c.aS j) := c.embed_eq_embedHom j (c.aS j)
abbrev Bd := c.em j (bd Φ)
theorem Bd_eq : c.Bd j = c.emM j (c.bS j) := c.embed_eq_embedHom j (c.bS j)
theorem Bd_ne : c.Bd j ≠ 0 := c.Bd_eq j ▸ c.b_ne j
theorem ex_D : ∃ D : MvPolynomial c.V (𝓞 K), D.totalDegree < cc Φ ∧ ∀ j, c.yO j D = c.Bd j := by
  obtain ⟨D, a, b⟩ := bd_int c.stM
  exact ⟨renameRingHom (W := c.V) Sum.inl D, lt_of_le_of_lt (totalDegree_renameRingHom_le (W := c.V) Sum.inl D) a, fun j => c.integralCoordinate_rename_eq_embed j b⟩
theorem degreeFiltration_filtration_and_mem_iff : MumfordTateTateForms.AW.Fil (c.CoverDegreeSubgroup j) ∧ ∀ m f, f ∈ c.CoverDegreeSubgroup j m ↔ ∃ P : MvPolynomial (Option c.V) (𝓞 K), P.totalDegree ≤ cc Φ * m ∧ c.Bd j ^ m * f = c.eO j P := by
  obtain ⟨D, a, b⟩ := c.ex_D
  obtain ⟨d, F, e⟩ := dn_fil (c.eO j) ((c.integralEval_rename_some j D).trans (b j)) ((totalDegree_renameRingHom_le _ _).trans a.le)
  have : c.CoverDegreeSubgroup j = d := funext fun m => (congrArg _ (e m).symm).trans (AddSubgroup.closure_eq _)
  exact this ▸ ⟨F, fun m f => Set.ext_iff.1 (e m) f⟩
theorem exists_pow_mul_mem_boundedDegree : ∃ N C, ∀ j, c.Bd j ^ N * c.em j (fun τ => Φ.a τ) ∈ CoordinatesOfDegreeLE (c.yO j) (c.cov.fr j) C := by
  obtain ⟨C₁, C, hb⟩ := c.base
  choose s hs using fun i : Fin c.d₀ => sz_int c.stM (f := rawAuxFunction Φ ^ (i + 1 : ℕ)) (isIntegral_algebraMap (x := (⟨_, pow_mem rawAuxFunction_mem_regular _⟩ : RegK Φ K)))
  choose P a b using fun i => hb 0 (Finset.univ.sup s) ⟨_, (c.X 0).le (pow_mem rawAuxFunction_mem_regular _)⟩ (pow_mem rawAuxFunction_mem_regular _)
    (((c.X 0).isSz c.stM).mono (hs i _ _ _) (Finset.le_sup (Finset.mem_univ i)))
  choose Q e d _ using fun i i' => MumfordTateTateForms.LU.exists_ringOfIntegers_lift_coeff_le (P i i') (b i i').2
  refine ⟨Finset.univ.sup s + C₁, C * (Finset.univ.sup s + 1), fun j => ⟨fun x' x => if (c.eβ j x').1 = (c.eβ j x).1 then renameRingHom (W := c.V) Sum.inl (Q (c.eβ j x).2 (c.eβ j x').2) else 0,
    fun x' x => ?_, fun x => ?_⟩⟩
  · dsimp only; split_ifs
    exacts [(totalDegree_renameRingHom_le _ _).trans ((d _ _).trans_le (b _ _).1), Nat.zero_le _]
  choose q u v using fun i => c.exists_eq_integralCoordinate_rename j (Q (c.eβ j x).2 i)
  have w : c.inM j (c.bS j) ^ (Finset.univ.sup s + C₁) * c.inM j (c.aS j) ^ ((c.eβ j x).2 + 1 : ℕ) = ∑ i, q i * c.inM j (c.aS j) ^ (i : ℕ) := Subtype.ext (funext fun τ => by
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    exact (a _ τ).trans (Finset.sum_congr rfl fun i _ => congrArg (· * _) (by rw [u, e])))
  have w' := congrArg (c.isC j) w
  simp only [map_mul, map_sum, map_pow, v] at w'
  rw [← (c.eβ j).symm.sum_comp, sum_prod_type, Finset.sum_eq_single (c.eβ j x).1 (fun _ _ h => by simp [h]) (by simp), Bd_eq, em_a]
  simp only [fr_em, Equiv.apply_symm_apply, if_true, map_mul, map_pow, mul_left_comm (c.yO j _), ← Finset.mul_sum]
  exact .trans (by unfold emM; simp only [RingHom.comp_apply]; ring) (congrArg _ w')
theorem pow_mul_mem_boundedDegree_of_degreeFiltration : ∃ N C, ∀ j m, ∀ f ∈ c.CoverDegreeSubgroup j m, c.Bd j ^ (N * m) * f ∈ CoordinatesOfDegreeLE (c.yO j) (c.cov.fr j) (C * m) := by
  obtain ⟨N, C, h⟩ := c.exists_pow_mul_mem_boundedDegree
  obtain ⟨D, -, b⟩ := c.ex_D
  refine ⟨N * cc Φ + 1, cc Φ * (C + N * D.totalDegree + 1), fun j m f a => ?_⟩
  obtain ⟨P, a, e⟩ := ((c.degreeFiltration_filtration_and_mem_iff j).2 m f).1 a
  have F := filtration_boundedDegree (c.yO j) (c.cov.fr j)
  have p := F.pow (b j ▸ mem_boundedDegree_totalDegree (c.yO j) (c.cov.fr j) D) N
  have := fil_ev F ((c.cov.y j).comp (MvPolynomial.C.comp (algebraMap _ K))) (·.elim (c.em j fun τ => Φ.a τ) fun u => c.cov.y j (.X u)) (C := C + N * D.totalDegree + 1)
    (fun r => (congrArg (· ∈ _) (c.integralCoordinate_C j r)).mpr (C_mem_boundedDegree_zero _ _ r)) (F.1 (by omega) p) (by
      rintro (_ | u)
      exacts [F.1 (by omega) (h j), F.1 (by omega) (F.2.2 _ 1 _ p _ ((congrArg (· ∈ _) (c.integralCoordinate_X j u)).mpr (X_mem_boundedDegree_one _ _ u)))]) P a
  convert this using 1
  · congr 1; ring
  · rw [add_mul, one_mul, pow_add, mul_assoc, e, ← pow_mul, mul_assoc]; rfl
theorem coordinate_X_mem_degree_one (u) : c.cov.y j (.X u) ∈ c.CoverDegreeSubgroup j 1 := c.ex_D.elim fun D a =>
  ((c.degreeFiltration_filtration_and_mem_iff j).2 _ _).2 ⟨_, le_trans (totalDegree_renameRingHom_le some _) (le_trans (totalDegree_mul_X_le D u) (le_trans a.1 (mul_one _).ge)), .symm ((c.integralEval_rename_some j _).trans ((map_mul (c.yO j) _ _).trans
    (congrArg₂ (· * ·) ((a.2 j).trans (pow_one _).symm) (c.integralCoordinate_X j u).symm)))⟩
theorem mem_of_mem_boundedDegree_coordinates (m) : ∀ f ∈ c.CoverDegreeSubgroup j m, f ∈ c.IntegralFunctionSubring j := fun f a => by
  obtain ⟨P, -, e⟩ := ((c.degreeFiltration_filtration_and_mem_iff j).2 m f).1 a
  have s : ∀ x : (c.X j).S, c.emM j x ∈ c.IntegralFunctionSubring j := fun x => Subring.subset_closure (.inl ⟨x, c.embed_eq_embedHom j x⟩)
  have i : c.emM j ⟨_, (c.X j).le inv_mem_regularFunctions⟩ * c.Bd j = 1 := by
    rw [Bd_eq, ← map_mul, ← map_one (c.emM j)]
    exact congrArg _ (Subtype.ext (funext fun τ => inv_mul_cancel₀ (bd_ne c.std.2.1 τ)))
  rw [show f = (_ * c.Bd j) ^ m * f by rw [i, one_pow, one_mul], mul_pow, mul_assoc, e]
  refine mul_mem (pow_mem (s _) _) (eval₂_mem (fun μ _ => ?_) ?_)
  · exact c.embedHom_const_eq_C j (f := ⟨_, (c.X j).le (Subring.subset_closure (.inl (Subring.subset_closure (.inl ⟨_, mem_localizedIntegers_one_iff.2 ⟨(P.coeff μ : K).2,
      (P.coeff μ).isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom⟩, rfl⟩))))⟩) rfl ▸ s _
  · rintro (_ | u)
    exacts [Subring.subset_closure (.inl ⟨c.aS j, rfl⟩), Subring.subset_closure (.inr ⟨u, rfl⟩)]
theorem exists_injective_hom_preserving_degree : ∃ ε : RegK Φ K →+* c.cov.S j, Function.Injective ε ∧ ∀ f, ε f = c.em j f ∧ ∀ m, f ∈ RegularFunctionsOfLinearDegree Φ K m → ε f ∈ c.CoverDegreeSubgroup j m := by
  refine ⟨(c.emM j).comp (Subring.inclusion (c.X j).le), (c.embedHom_injective j).comp (Subring.inclusion_injective _), fun f => ⟨(c.embed_eq_embedHom j ⟨_, (c.X j).le f.2⟩).symm, fun m a =>
    (AddSubgroup.closure_le ((c.CoverDegreeSubgroup j m).comap ((c.emM j).comp (Subring.inclusion (c.X j).le)).toAddMonoidHom)).2 ?_ a⟩⟩
  rintro f ⟨P, a, b⟩
  refine ((c.degreeFiltration_filtration_and_mem_iff j).2 m _).2 ⟨_, le_trans (totalDegree_renameRingHom_le (W := Option c.V) (Option.map Sum.inl) P) a, ?_⟩
  let Λ : MvPolynomial (Option (Fin n)) (𝓞 K) →+* TowerFunctionSubring (c.X j) := eval₂Hom ((c.cM j).comp (algebraMap _ K)) (·.elim (c.inM j (c.aS j)) fun i => c.inM j ((c.X j).y i))
  rw [eO]
  refine .trans ?_ (eval2Hom_renameRingHom_eq _ _ _ ((c.isC j).comp Λ) (fun r => ?_) (fun i => ?_) P).symm
  rotate_left
  · rw [RingHom.comp_apply _ Λ, eval₂Hom_C]; exact (c.isC_C j _).symm
  · rw [RingHom.comp_apply _ Λ, eval₂Hom_X']; cases i; exacts [c.embed_eq_embedHom j (c.aS j), (c.embedHom_coord_eq_X j _).symm]
  rw [Bd_eq, ← map_pow]
  refine (map_mul (c.emM j) _ _).symm.trans (congrArg (c.isC j) (Subtype.ext (funext fun τ => (b τ).trans ?_)))
  exact hom_ev _ _ ((Pi.evalRingHom _ τ).comp (TowerFunctionSubring (c.X j)).subtype) _ _ (fun _ => rfl) (by rintro (_ | i) <;> rfl) P
end Cx
end TranscendenceDegreeOne.E
