import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.CongruenceCohomology

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Matrix Chevalley Module Filter Topology
open GaussianFoundations.Ideles (Place mem_integers norm_nat_le near)
variable {ι n F R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field F] [NumberField F] {w : Place F} {l M : ℕ}
  [CommRing R] [CommRing S]

structure Large (l : ℕ) : Prop where
  card : Fintype.card n < l
  proj (r : Set (n × n)) : ∃ (k : ℕ) (π : (ι → ℤ) →+ ι → ℤ), k.Coprime l ∧ (∀ p ∈ r, π (G.wt p.1) = π (G.wt p.2)) ∧
    ∀ x, k • (π x - x) ∈ Submodule.span ℤ ((fun p => G.wt p.1 - G.wt p.2) '' r)

theorem exists_projection {V : Type} [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup V] [Module R V] [Module.Finite R V] (Λ : Submodule R V) :
    ∃ k : R, k ≠ 0 ∧ ∃ π : V →ₗ[R] V, (∀ x ∈ Λ, π x = 0) ∧ ∀ x, k • (π x - x) ∈ Λ := by
  let T := Submodule.torsion R (V ⧸ Λ)
  obtain ⟨s, e⟩ := (T.mkQ ∘ₗ Λ.mkQ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (T.mkQ_surjective.comp Λ.mkQ_surjective))
  obtain ⟨k, kills, ne⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (Submodule.torsion_isTorsion (R := R) (M := V ⧸ Λ))
  refine ⟨k, nonZeroDivisors.ne_zero ne, s ∘ₗ T.mkQ ∘ₗ Λ.mkQ, fun x m => by simp [(Submodule.Quotient.mk_eq_zero Λ).2 m], fun x => (Submodule.Quotient.mk_eq_zero Λ).1 ?_⟩
  exact congr($(Submodule.mem_annihilator.1 kills ⟨_, (Submodule.Quotient.eq T).1 congr($e (T.mkQ (Λ.mkQ x)))⟩ trivial).1)

theorem eventually_large : ∀ᶠ l in atTop, l.Prime → Large G l := by
  choose k ne π zero h using fun r : Set (n × n) => exists_projection (Submodule.span ℤ ((fun p => G.wt p.1 - G.wt p.2) '' r))
  filter_upwards [eventually_gt_atTop (Fintype.card n), eventually_all.2 fun r => eventually_gt_atTop (k r).natAbs] with l a b prime
  refine ⟨a, fun r => ⟨_, π r, (Nat.coprime_of_lt_prime (by simp [ne]) (b r) prime).symm, fun p m => ?_, fun x => ?_⟩⟩
  · simpa [sub_eq_zero] using zero r _ (Submodule.subset_span ⟨p, m, rfl⟩)
  · rw [← natCast_zsmul, ← Int.sign_mul_self, mul_smul]; exact Submodule.smul_mem _ _ (h r x)

theorem mem_of_separates {A : Subalgebra R (n → R)} {x f : n → R} (m : x ∈ A) (h : ∀ a b, f a ≠ f b → IsUnit (x a - x b)) : f ∈ A := by
  classical
  let s (a b) : n → R := Ring.inverse (x a - x b) • (x - x b • 1)
  let e (c) : n → R := 1 - ∏ a with f a = c, (1 - ∏ b with f b ≠ c, s a b)
  have (c : R) (a) : e c a = if f a = c then 1 else 0 := by
    simp only [e, Pi.sub_apply, Finset.prod_apply, Pi.one_apply]
    split_ifs with p
    · rw [Finset.prod_eq_zero (i := a) (by simpa), sub_zero]
      rw [Finset.prod_eq_one fun b m => by simpa [s] using Ring.inverse_mul_cancel _ (h a b (by grind)), sub_self]
    · rw [Finset.prod_eq_one fun b _ => by rw [Finset.prod_eq_zero (i := a) (by simpa) (by simp [s]), sub_zero], sub_self]
  rw [show f = ∑ c ∈ .image f .univ, c • e c by ext; simp [this]]
  exact sum_mem fun _ _ => A.smul_mem (sub_mem (one_mem _) (prod_mem fun _ _ => sub_mem (one_mem _)
    (prod_mem fun _ _ => A.smul_mem (sub_mem m (A.smul_mem (one_mem _) _)) _))) _

theorem conj_mem_of_separates [Algebra R S] {y z : ι → Rˣ} (h : ∀ a b, char (G.wt a) y ≠ char (G.wt b) y → IsUnit ((char (G.wt a) z).1 - char (G.wt b) z))
    (k : G.points S) {A : Subalgebra R (Matrix n n S)} (m : (k * G.mapPoints (algebraMap R S) (toral G z) * k⁻¹).1.1 ∈ A) :
    (k * G.mapPoints (algebraMap R S) (toral G y) * k⁻¹).1.1 ∈ A :=
  mem_of_separates (A := A.comap ((MulSemiringAction.toAlgHom R _ (ConjAct.toConjAct k.1)).comp ((Algebra.ofId R S).mapMatrix.comp (diagonalAlgHom R))))
    (x := fun a => char (G.wt a) z) (f := fun a => char (G.wt a) y) m fun a b ne => h a b (mt (congrArg _) ne)

theorem map_toral (f : R →+* S) (z) : G.mapPoints f (toral G z) = toral G fun i => Units.map f (z i) := Subtype.ext (G.map_torus f z)

theorem hom_char (φ : Rˣ →* Sˣ) (μ z) : char μ (φ.compLeft ι z) = φ (char μ z) := by simp [char]

theorem continuous_toral [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [G.Generates R] : Continuous (toral G (R := R)) :=
  G.isClosedEmbedding_points.continuous_iff.2 (Continuous.matrix_diagonal (continuous_pi fun a =>
    Units.continuous_val.comp (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (G.wt a i))))

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion F w
local notation "O" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F w
variable {G} {N : w.adicCompletion F} {z : ι → (w.adicCompletion F)ˣ}

theorem norm_char_sub_one (le : ‖N‖ ≤ 1) {k} (m : k * toral G z * k⁻¹ ∈ cong G N) (b) : ‖(char (G.wt b) z).1 - 1‖ ≤ ‖N‖ := by
  have : Nonempty n := ⟨b⟩
  obtain ⟨a, max⟩ := Finite.exists_max (‖k.1 · b‖)
  have pos : 0 < ‖k.1 a b‖ := not_le.1 fun h => k.1.det_ne_zero (det_eq_zero_of_column_eq_zero b fun c => norm_le_zero_iff.1 ((max c).trans h))
  have : (((k * toral G z * k⁻¹).1.1 - 1) * k.1.1) a b = ((char (G.wt b) z).1 - 1) * k.1 a b := by
    rw [sub_mul, one_mul, show (k * toral G z * k⁻¹).1.1 * k.1.1 = k.1.1 * (G.torus z).1 from congr($(inv_mul_cancel_right (k * toral G z) k).1.1),
      coe_torus, Matrix.sub_apply, mul_diagonal]; ring
  rw [← mul_le_mul_iff_left₀ pos, ← norm_mul, ← this]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => norm_mul_le_of_le ((mem_cong le).1 m a c) (max c)

theorem twistedNorm_surjective {k : Type} [Field k] [Finite k] {θ : k →+* k} (prime : (orderOf θ).Prime) (x) : ∃ y, twistedNorm θ y (orderOf θ) = x ∨ θ x ≠ x := by
  obtain ⟨s, σ, d, ne, rfl⟩ := exists_fixedField prime
  refine exists_or.2 (or_iff_not_imp_right.2 fun fix => ?_)
  obtain ⟨x, rfl⟩ := exists_of_fixed (d ▸ prime) ne (by simpa using fix : σ x = x)
  obtain ⟨y, rfl⟩ := FiniteField.norm_surjective s k x
  exact ⟨y, by rw [Algebra.norm_eq_prod_automorphisms, prod_aut (d ▸ prime) ne, twistedNorm_eq_prod, d]; simp⟩

theorem exists_approx [IsLocalRing R] {s : Type} [Field s] [Finite s] {r : R →+* s} {θ : R →+* R} {τ : s →+* s} (prime : (orderOf τ).Prime) (big : Large G (orderOf τ))
    (onto : Function.Surjective r) (semi : Function.Semiconj r θ τ) {z : ι → Rˣ} (fix : ∀ i, θ (z i) = z i) : ∃ (k : ℕ) (y : ι → Rˣ), k.Coprime (orderOf τ) ∧
    (∀ a b, char (G.wt a) y ≠ char (G.wt b) y → IsUnit ((char (G.wt a) z).1 - char (G.wt b) z)) ∧
      ∀ i, r ((z i / Units.map (normHom θ (orderOf τ)) (y i)) ^ k).1 = r 1 := by
  have := IsLocalHom.of_surjective r onto
  let ρ := Units.map (r : R →* s)
  let Nm := Units.map (normHom θ (orderOf τ))
  have (i : ι) : ∃ y, ρ (Nm y) = ρ (z i) := by
    obtain ⟨y, e⟩ := onto.exists.1 (twistedNorm_surjective prime (r (z i)))
    replace e := e.resolve_right (by simp [← semi.eq, fix])
    have : IsUnit y := .of_map r _ (Ne.isUnit fun zero => ((z i).isUnit.map r).ne_zero (by rw [← e, zero, twistedNorm_fixed _ (map_zero _), zero_pow prime.ne_zero]))
    exact ⟨this.unit, Units.ext ((map_twistedNorm r semi y _).trans e)⟩
  choose y hy using this
  obtain ⟨k, π, co, same, mem⟩ := big.proj {p | ρ (char (G.wt p.1) z) = ρ (char (G.wt p.2) z)}
  have e (μ) : char μ (fun i => char (π (Pi.single i 1)) y) = char (π μ) y := char_eq μ ((charHom y).comp π)
  refine ⟨k, fun i => char (π (Pi.single i 1)) y, co, fun a b ne => .of_map r _ (Ne.isUnit fun zero => ne ?_), fun i => ?_⟩
  · rw [e, e, same (a, b) (Units.ext (sub_eq_zero.1 ((map_sub r ..).symm.trans zero)))]
  have (μ : ι → ℤ) : ρ (Nm (char μ y)) = ρ (char μ z) := by simp [char, hy]
  have one (μ) : ρ (char (π μ) z) ^ k = ρ (char μ z) ^ k := by
    obtain ⟨φ, h⟩ : ∃ φ : (ι → ℤ) →+ Additive sˣ, ∀ μ, φ μ = .ofMul (ρ (char μ z)) := ⟨.mk' (fun μ => .ofMul (ρ (char μ z))) (by simp [char_add]), fun _ => rfl⟩
    have := (Submodule.span_le (p := LinearMap.ker φ.toIntLinearMap)).2 (Set.image_subset_iff.2 fun p m => by simpa [sub_eq_zero, h (G.wt _)] using m) (mem μ)
    rw [LinearMap.mem_ker, φ.coe_toIntLinearMap, map_nsmul, map_sub, nsmul_sub, sub_eq_zero, h, h, ← ofMul_pow, ← ofMul_pow] at this
    exact Additive.ofMul.injective this
  exact congrArg Units.val (show ρ ((z i / Nm _) ^ k) = ρ 1 by rw [map_pow, map_div, this, div_pow, one]; simp)

namespace IsTame
variable {θ : w.adicCompletion F →+* w.adicCompletion F} (h : IsTame θ l M)
include h

theorem exists_root (big : Large G l) (fix : ∀ i, θ (z i) = z i) {g} (m : g * toral G z * g⁻¹ ∈ cong G (M : K)) : ∃ y : ι → Kˣ,
    (∀ i, ‖(y i).1‖ = 1 ∧ twistedNorm θ (y i).1 l = z i) ∧ ∀ k, k * toral G z * k⁻¹ ∈ cong G (M : K) → k * toral G y * k⁻¹ ∈ cong G (M : K) := by
  have le := norm_nat_le w M
  let up := Units.map (algebraMap O K : O →* K)
  have unit (x : Kˣ) (p : x.1 ∈ O) (q : x⁻¹.1 ∈ O) : ‖x.1‖ = 1 := (mem_integers.1 p).antisymm (by simpa [inv_le_one₀] using mem_integers.1 q)
  have int {z} (m : g * toral G z * g⁻¹ ∈ cong G (M : K)) (a) : (char (G.wt a) z).1 ∈ O := by
    simpa using add_mem (mem_integers.2 ((norm_char_sub_one le m a).trans le)) (one_mem O)
  have int' (a) : (char (G.wt a) z)⁻¹.1 ∈ O := map_inv (char _) z ▸ int (by simpa [mul_assoc] using inv_mem m) a
  have small (lt : ‖(M : K)‖ < 1) (i) : z i ∈ near K one_pos := char_single z i ▸ G.char_mem (near K one_pos).1
    (fun a => ⟨unit _ (int m a) (int' a), (norm_char_sub_one le m a).trans_lt lt⟩) _
  choose x hx using fun i => char_single z i ▸ G.char_mem up.range
    (fun a => ⟨⟨⟨_, int m a⟩, ⟨_, int' a⟩, Subtype.ext (Units.mul_inv _), Subtype.ext (Units.inv_mul _)⟩, Units.ext rfl⟩) (Pi.single i 1)
  obtain rfl : (fun i => up (x i)) = z := funext hx
  let ψ (k) := (MulAut.conj k).toMonoidHom.comp ((G.mapPoints (algebraMap O K)).comp (toral G))
  obtain ⟨H, closed, mem⟩ : ∃ H : Subgroup (ι → (O)ˣ), IsClosed H.carrier ∧ ∀ y, y ∈ H ↔ ∀ k, ψ k x ∈ cong G (M : K) → ψ k y ∈ cong G (M : K) :=
    ⟨⨅ k : {k // ψ k x ∈ cong G (M : K)}, (cong G (M : K)).comap (ψ k), (congrArg IsClosed Subgroup.coe_iInf).mpr (isClosed_iInter fun k =>
      (isCompact_cong le).isClosed.preimage ((IsTopologicalGroup.continuous_conj k.1).comp ((continuous_mapPoints continuous_subtype_val).comp (continuous_toral G)))),
      fun _ => Subgroup.mem_iInf.trans Subtype.forall⟩
  have poly {y} (sep : ∀ a b, char (G.wt a) y ≠ char (G.wt b) y → IsUnit ((char (G.wt a) x).1 - char (G.wt b) x)) (u : ‖(M : K)‖ = 1) : y ∈ H := (mem y).2 fun k => by
    simp only [mem_cong_unit u, ← mem_integers]
    exact conj_mem_of_separates G sep k (A := { (O).toSubring.matrix with algebraMap_mem' := fun c a b => by by_cases h : a = b <;> simp [algebraMap_matrix_apply, h] })
  let Nm := (Units.map (normHom h.int l)).compLeft ι
  let T := ((Units.map (h.int : O →* O)).compLeft ι).eqLocus (.id _)
  have memT {y} : y ∈ T ↔ ∀ i, h.int (y i) = y i := funext_iff.trans (forall_congr' fun _ => Units.ext_iff)
  have fx (i) : h.int (x i) = x i := Subtype.ext (fix i)
  have pow {y} (m : y ∈ H ⊓ T) : y ^ l ∈ H.map Nm := ⟨y, m.1, funext fun i => Units.ext (twistedNorm_fixed _ (memT.1 m.2 i) l)⟩
  have mx : x ∈ H ⊓ T := ⟨(mem x).2 fun _ => id, memT.2 fx⟩
  obtain ⟨k, y, co, my, mN, near⟩ : ∃ (k : ℕ) (y : _), k.Coprime l ∧ y ∈ H ∧ Nm y ∈ H ∧ ∀ i, ‖(((x / Nm y) ^ k) i).1.1 - 1‖ < 1 := by
    obtain lt | u := le.lt_or_eq
    · exact ⟨1, 1, by simp, one_mem _, by rw [map_one]; exact one_mem _, fun i => by rw [map_one, div_one, pow_one]; exact (small lt i).2⟩
    obtain ⟨s, _, _, r, τ, onto, eq, semi, rfl⟩ := h.exists_residue u
    obtain ⟨k, y, co, sep, near⟩ := exists_approx h.prime big onto semi fx
    exact ⟨k, y, co, poly sep u, poly (fun a b ne => sep a b fun e => ne (by rw [hom_char, hom_char, e])) u, fun i => (eq _ 1).1 (near i)⟩
  obtain ⟨p, lt, cp⟩ := h.exists_char
  have cT : IsClosed T.carrier := isClosed_eq (continuous_pi fun i => (Continuous.units_map (h.int : O →* O)
    ((h.continuous.comp continuous_subtype_val).subtype_mk _)).comp (continuous_apply i)) continuous_id
  obtain ⟨r, mr, e⟩ := Norms.exists_root (H := H ⊓ T) (closed.inter cT).isCompact (pow_mem (div_mem mx (y := Nm y) ⟨mN, memT.2 fun i =>
    (y i).isUnit.mul_left_cancel ((twistedNorm_semiconj h.int (h.int_order _)).trans (mul_comm ..))⟩) k) (tendsto_pi_nhds.2 fun i =>
      ((continuous_subtype_val.comp Units.continuous_val).isClosedEmbedding (Subtype.val_injective.comp Units.val_injective)).tendsto_nhds_iff.2
        (tendsto_pow_pow lt (near i))) h.prime.pos cp
  obtain ⟨y, my, e⟩ := mem_of_coprime co (by simpa [e, div_pow] using mul_mem (pow mr) (pow_mem (H.mem_map_of_mem Nm my) k)) (pow mx)
  refine ⟨fun i => up (y i), fun i => ⟨unit _ (y i).1.2 (y i)⁻¹.1.2, (map_twistedNorm (O).subtype (θ := h.int) (fun _ => rfl) (y i) l).symm.trans congr(($e i).1.1)⟩, ?_⟩
  simp only [up, ← map_toral]; exact (mem y).1 my

end IsTame
end ArthurParameters.Change.Norms
