import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ValuationRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ClassicalPointExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.GenericTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.NullCone
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.IrrationalWeightFractions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFractions
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Chars Function IsLocalRing
attribute [local instance 2000] Ring.toIntAlgebra

variable {p : ℕ} [Fact p.Prime] {μ G Λ C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (E : Edge p G)
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [Finite μ] {κ : μ → Type} [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)] {r : μ → ℕ} {m₀ : μ} {k : ℕ}
  {y b : MvPolynomial (FormCoefficientIndex κ) ℤ} {s : Finset (MvPolynomial (FormCoefficientIndex κ) ℤ)}

variable {E} in
theorem IsWeights.hol {P : Chars G C → C} (h : IsWeights E P) : Chars.Hol P := by
  obtain ⟨α, s, c, κ, _, -, -, e⟩ := h
  rw [funext e]
  exact Chars.Hol.prod _ fun i _ => (hol_logForm (p := p) _).add (.const _)

theorem Forced.exists_hol {𝔸 : Type} [CommRing 𝔸] {A : FormCoefficientIndex κ → 𝔸} (h : Forced r m₀ A k y b s) (hb : b ∈ s) (b0 : b.aeval A ≠ 0)
    {a : Chars G C → FormCoefficientIndex κ → C} (hol : ∀ f : MvPolynomial _ ℤ, E.HolNear fun χ => f.aeval (a χ))
    (eq : ∀ f ∈ s, (∀ᶠ χ in E.near C, f.aeval (a χ) = 0) ↔ f.aeval A = 0) (ext : ∀ m, Extends E (r m) fun χ t J => a χ ⟨m, t, J⟩) :
    ∃ P f : Chars G C → C, IsWeights E P ∧ Chars.Hol f ∧ ∀ᶠ χ in E.near C, P χ ^ k * y.aeval (a χ) = f χ * b.aeval (a χ) := by
  choose P hP U hU ext using ext
  obtain ⟨c, cy, cs⟩ := ((hol y).eventually.and (s.eventually_all.2 fun f _ => (hol f).eventually)).exists
  have near : ∀ᶠ χ in E.near C, (∀ m, χ ∈ U m) ∧ ∀ f ∈ s, f.aeval A = 0 → f.aeval (a χ) = 0 :=
    (eventually_all.2 hU).and (s.eventually_all.2 fun f m => eventually_imp_distrib_left.2 (eq f m).2)
  obtain ⟨𝒰, ρ, ρ1, mem, near, spread, gen⟩ := exists_generic E c near
  have near := eventually_iff.2 (Ultrafilter.mem_coe.2 near)
  have eq (f) (m : f ∈ s) : (∀ᶠ χ in 𝒰, f.aeval (a χ) = 0) ↔ f.aeval A = 0 :=
    ⟨fun z => (eq f m).1 (spread _ (cs f m) z), fun z => near.mono fun _ h => h.2 f m z⟩
  have nb := Ultrafilter.eventually_not.2 (mt (eq b hb).1 b0)
  have one (t : ℝ) (t1 : t < 1) : ∃ q : Chars G C → C, Approx (ball C .univ t) q ∧ ∀ᶠ χ in 𝒰, q χ * b.aeval (a χ) = P m₀ χ ^ k * y.aeval (a χ) := by
    obtain ⟨ϖ, h0, lt, h1⟩ := Laurent.exists_norm_btwn p C one_pos (max_lt ρ1 t1)
    rw [max_lt_iff] at lt
    have := tateAlg.isDomain (p := p) G h0 h1
    have := tateAlg.ufd (p := p) G h0 h1
    have af := affinoid_ball (p := p) (G := G) (C := C) h1
    have ext := (ext · ϖ h0 h1)
    have gen := gen _ lt.1.le
    have sub := ball_mono (C := C) (D := (.univ : Set G)) lt.2.le
    have mem := mem_of_superset mem (ball_mono lt.1.le)
    let X := ball C (.univ : Set G) ‖ϖ‖
    obtain ⟨𝒱, hV⟩ : ∃ 𝒱 : Ultrafilter X, map Subtype.val (𝒱 : Filter X) = 𝒰 :=
      ⟨𝒰.comap Subtype.coe_injective (by simpa), map_comap_of_mem (by simpa)⟩
    simp only [← hV, eventually_map] at near gen eq ⊢
    obtain ⟨K, _, ψ, hψ⟩ : ∃ (K : Type) (_ : Field K) (ψ : (X → C) →+* K), ∀ f g, ψ f = ψ g ↔ ∀ᶠ χ in 𝒱, f χ = g χ :=
      ⟨Germ (𝒱 : Filter X) C, inferInstance, Germ.coeRingHom _, fun _ _ => Germ.coe_eq⟩
    have ψ0 (f) : ψ f = 0 ↔ ∀ᶠ χ in 𝒱, f χ = 0 := ψ.map_zero ▸ hψ f 0
    have inj : Injective (ψ.comp (tateAlg X).val.toRingHom) := (injective_iff_map_eq_zero _).2 fun f z => by
      obtain ⟨F, hF, e⟩ := (mem_tateAlg af).1 f.2
      exact Subtype.ext (funext fun χ => (e χ).trans (gen F hF (by simpa only [← e] using (ψ0 f.1).1 z) _ χ.2))
    have eq (f) (m : f ∈ s) : (f.aeval fun i => ψ fun χ => a χ i) = 0 ↔ f.aeval A = 0 := by rw [aeval_pi, ψ0, ← eq f m]
    obtain ⟨q, hq⟩ := mem_range_of_primes inj
      (x := ψ (P m₀ ·) ^ k * (y.aeval fun i => ψ fun χ => a χ i) / b.aeval fun i => ψ fun χ => a χ i) fun π hπ ℋ val all inv => by
        obtain ⟨x, m, e⟩ := h K ℋ _ (fun m => ψ (P m ·)) val eq fun m => by
          obtain ⟨β, z, δ, g, nd, g0, H⟩ := ext m π hπ
          obtain ⟨e, me, inv⟩ := inv δ nd
          have H := ((Ultrafilter.eventually_not.2 (mt (ψ0 g.1).2 ((map_ne_zero_iff _ inj).2 g0))).and near).mono fun χ k => H χ k.1 (k.2.1 m)
          refine ⟨all ⟨_, (mem_tateAlg af).2 ⟨_, (hP m).hol _ af, fun _ => rfl⟩⟩, β, fun J a => ψ (z J a).1, ψ δ.1, e, me, inv, fun _ _ => all _,
            .limit ψ (fun f g => (hψ f g).2) (H.mono fun _ k => k.1), ?_⟩
          rw [← map_mul]; exact .limit ψ (fun f g => (hψ f g).2) (H.mono fun _ k => k.2)
        rwa [e, mul_div_cancel_right₀ _ (mt (eq b hb).1 b0)]
    obtain ⟨F, hF, e⟩ := (mem_tateAlg af).1 q.2
    rw [eq_div_iff (mt (eq b hb).1 b0), aeval_pi, aeval_pi, RingHom.comp_apply, ← map_pow, ← map_mul, ← map_mul, hψ] at hq
    exact ⟨F, hF.mono sub, hq.mono fun χ h => e χ ▸ h⟩
  choose! q ap e using one
  have same {t u} (t0 : ρ ≤ t) (le : t ≤ u) (u1 : u < 1) (χ) (m : χ ∈ ball C .univ t) : q t χ = q u χ :=
    sub_eq_zero.1 (gen t t0 _ ((ap t (le.trans_lt u1)).sub ((ap u u1).mono (ball_mono le))) (by
      filter_upwards [e t (le.trans_lt u1), e u u1, nb] with χ x y n using sub_eq_zero.2 (mul_right_cancel₀ n (x.trans y.symm))) χ m)
  have rad (χ : Chars G C) : ∃ t, ρ ≤ t ∧ t < 1 ∧ χ ∈ ball C .univ t := by
    obtain ⟨t, -, t1, m⟩ := Chars.exists_ball (p := p) χ
    exact ⟨_, le_max_left _ _, max_lt ρ1 t1, ball_mono (le_max_right _ _) m⟩
  choose R R0 R1 Rm using rad
  have glue {t} (t0 : ρ ≤ t) (t1 : t < 1) (χ) (m : χ ∈ ball C .univ t) : q t χ = q (R χ) χ :=
    (le_total t (R χ)).elim (fun l => same t0 l (R1 χ) χ m) fun l => (same (R0 χ) l t1 χ (Rm χ)).symm
  have H : Chars.Hol fun χ => q (R χ) χ := (Chars.hol_iff (p := p)).2 fun t _ t1 =>
    ((ap _ (max_lt ρ1 t1)).congr (glue (le_max_left _ _) (max_lt ρ1 t1))).mono (ball_mono (le_max_right _ _))
  refine ⟨_, _, hP m₀, H, (spread _ (((((hP m₀).hol.pow k).holAt (E := E) _).mul cy).sub ((H.holAt (E := E) _).mul (cs b hb))) ?_).mono fun _ => sub_eq_zero.1⟩
  filter_upwards [e ρ ρ1, mem] with χ e m
  rw [← glue le_rfl ρ1 χ m, e, sub_self]

variable [CommRing Λ] [IsDomain Λ]

section
variable [IsDiscreteValuationRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

theorem exists_measure_of_smul {q : Λ} (n : q ≠ 0) {x : E.𝔸 Λ} {a : Iwasawa Λ G} (e : algebraMap (Iwasawa Λ G) _ (algebraMap _ _ q) * x = algebraMap _ _ a) :
    ∃ a : Iwasawa Λ G, x = algebraMap _ _ a := by
  induction q using WfDvdMonoid.induction_on_irreducible generalizing a with
  | zero => exact (n rfl).elim
  | unit u h => exact h.exists_left_inv.elim fun v h => ⟨algebraMap _ _ v * a, by rw [map_mul, ← e, ← mul_assoc, ← map_mul, ← map_mul, h]; simp⟩
  | mul q π q0 h ih =>
    have : CharP (ResidueField Λ) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p Λ))
    have z : a ∈ RingHom.ker (Iwasawa.mapCoeff G (residue Λ)) := E.algebraMap_injective (by
      simpa [Edge.spec, (residue_eq_zero_iff π).2 h.1] using congrArg (E.spec (residue Λ)) e.symm)
    rw [Iwasawa.ker_mapCoeff (hf := IsNoetherian.noetherian _), ker_residue, h.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at z
    obtain ⟨a, rfl⟩ := z
    simp only [map_mul, mul_assoc] at e
    exact ih q0 (mul_left_cancel₀ ((map_ne_zero_iff _ E.algebraMap_injective).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 h.ne_zero)) e)

theorem Forced.exists_measure {A : FormCoefficientIndex κ → E.𝔸 Λ} (h : Forced r m₀ A k y b s) (hb : b ∈ s) (b0 : b.aeval A ≠ 0) {x} (hx : y.aeval A = x * b.aeval A)
    {ι : Λ →+* C} (hι : IsPoint ι) (hi : Injective ι) (ov : ∀ i, (A i).IsOver) (ext : ∀ m, Extends (C := C) E (r m) fun χ t J => E.val ι (A ⟨m, t, J⟩) χ) :
    ∃ a : Iwasawa Λ G, x = algebraMap _ _ a := by
  have val (f : MvPolynomial (FormCoefficientIndex κ) ℤ) : (f.aeval A).IsOver ∧ ∀ᶠ χ in E.near C, E.val ι (f.aeval A) χ = f.aeval fun i => E.val ι (A i) χ := by
    induction f using MvPolynomial.induction_on with
    | C n =>
      simp only [eq_intCast, map_intCast]
      rw [← map_intCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)), ← map_intCast (algebraMap Λ (Iwasawa Λ G))]
      exact ⟨Bdry.isOver_algebraMap _, (E.val_algebraMap (C := C) hι).mono fun χ h => by rw [h, ev_algebraMap (p := p), map_intCast]⟩
    | add f g a b =>
      simp only [map_add]
      exact ⟨a.1.add b.1, by filter_upwards [E.val_add (C := C) hι a.1 b.1, a.2, b.2] with χ x y z; rw [x, y, z]⟩
    | mul_X f i a =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact ⟨a.1.mul (ov i), by filter_upwards [E.val_mul (C := C) hι a.1 (ov i), a.2] with χ x y; rw [x, y]⟩
  obtain ⟨P, f, ⟨α, t, c, d, ν, hℓ, hν, eP⟩, hf, e⟩ := h.exists_hol E hb b0 (a := fun (χ : Chars G C) i => E.val ι (A i) χ)
    (fun f => (E.overFun_val (C := C) hι (val f).1).1.congr (val f).2) (fun f _ => by
      refine ⟨fun z => ?_, fun z => by filter_upwards [(val f).2, E.val_zero (C := C) hι] with χ a b; rw [← a, z, b]⟩
      refine E.eq_of_val_eq (C := C) hι hi (val f).1 (by simpa using (val 0).1) 1 fun ξ _ => Eventually.frequently (E.along_le _ ?_)
      filter_upwards [(val f).2, E.val_zero (C := C) hι, z] with χ a b z; rw [a, b, z]) ext
  obtain ⟨g, hg, ⟨M, hM⟩, -, e⟩ := E.lemma7_fraction hι hi (val b).1 (val y).1 b0 (Finset.range k ×ˢ t) (c ·.2) (d ·.2) ν
    (fun _ m => hℓ _ (Finset.mem_product.1 m).2) (fun _ m => hν _ (Finset.mem_product.1 m).2) hf (by
      filter_upwards [e, (val b).2, (val y).2] with χ e u v
      rw [u, v, ← e, eP, Finset.prod_product]; simp only [Finset.prod_const, Finset.card_range])
  obtain ⟨n, a, e⟩ := E.exists_measure_of_bounded hι hi (val b).1 (val y).1 hg hM e
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have := ι.charZero
  rw [hx, ← mul_assoc] at e
  exact exists_measure_of_smul E (q := (p : Λ) ^ n) (a := a) (pow_ne_zero _ (NeZero.ne _)) (by simpa only [map_pow, map_natCast] using mul_right_cancel₀ b0 e)
end

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

theorem Forced.exists_measure_of_dense {A : FormCoefficientIndex κ → E.𝔸 Λ} (h : Forced r m₀ A k y b s) (b0 : b.aeval A ≠ 0) {x} (hx : y.aeval A = x * b.aeval A)
    (ext : ∀ b ≠ 0, ∃ x : CPt p Λ, x.f b ≠ 0 ∧ ∀ m, x.Extends E (r m) fun t J => A ⟨m, t, J⟩) : ∃ a : Iwasawa Λ G, x = algebraMap _ _ a := by
  classical
  choose z nz ext using fun b : {b : Λ // b ≠ 0} => ext b b.2
  let c := ∏ f ∈ insert b s with f.aeval A ≠ 0, f.aeval A
  refine E.exists_measure_of_spec (fun i : {i // E.spec (z i).f c ≠ 0} => (z i).f) (fun a ha => ?_) fun ⟨i, n⟩ => ?_
  · have : c * algebraMap Λ _ a = 0 := E.eq_zero_of_spec (fun i => (z i).f) (fun a h => by_contra fun n => nz ⟨a, n⟩ (h _)) fun i => by
      rw [map_mul]; exact mul_eq_zero_of_ne_zero_imp_eq_zero fun n => by rw [Edge.spec_algebraMap, ha ⟨i, n⟩, map_zero]
    have := (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ m => (Finset.mem_filter.1 m).2)
    rwa [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), map_eq_zero_iff _ E.algebraMap_injective, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)] at this
  have eq (f) (m : f ∈ insert b s) : (f.aeval fun k => E.spec (z i).f (A k)) = 0 ↔ f.aeval A = 0 := by
    rw [← map_aeval_int]
    exact ⟨fun e => by_contra fun k => n (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨m, k⟩) e), fun e => by rw [e, map_zero]⟩
  have h' : Forced r m₀ (fun k => E.spec (z i).f (A k)) k y b (insert b s) := fun K _ ℋ a P v e =>
    h K ℋ a P v fun f m => (e f (Finset.mem_insert_of_mem m)).trans (eq f (Finset.mem_insert_of_mem m))
  exact h'.exists_measure E (Finset.mem_insert_self _ _) (mt (eq b (Finset.mem_insert_self _ _)).1 b0) (by rw [← map_aeval_int, ← map_aeval_int, hx, map_mul])
    (z i).point (z i).inj (fun k => (ext i k.1).isOver k.2.1 k.2.2) fun m => (ext i m).out

theorem Forms.analytic_of_forced {D : R.Setting p} {𝔸 : Type} [CommRing 𝔸] [IsDomain 𝔸] [CharZero 𝔸] {F : Forms D 𝔸} {L : D.Layer} {Q} {S : Set 𝔸}
    (h : letI A (k : FormCoefficientIndex fun m => (cond m L ⊤).Places Q) := F.lay _ Q k.2.1 k.2.2
      ∀ k y b s x, Forced (fun m => (cond m L ⊤).r) true A k y b s → b.aeval A ≠ 0 → y.aeval A = x * b.aeval A → x ∈ S) : F.Analytic S L Q := by
  let A (k : FormCoefficientIndex fun m => (cond m L ⊤).Places Q) := F.lay _ Q k.2.1 k.2.2
  have le : Subring.closure (F.coeffs L Q) ≤ (MvPolynomial.aeval (R := ℤ) A).toRingHom.range := Subring.closure_le.2 (by
    rintro _ ⟨M, rfl | rfl, t, J, rfl⟩
    exacts [⟨.X ⟨true, t, J⟩, MvPolynomial.aeval_X _ _⟩, ⟨.X ⟨false, t, J⟩, MvPolynomial.aeval_X _ _⟩])
  intro k a no b hb b0 hy
  obtain ⟨b, rfl⟩ := le hb
  obtain ⟨y, e⟩ := le hy
  rw [mul_comm] at e
  obtain ⟨K, _, c, j, ℋ, P, hj, v, n, fr⟩ := exists_of_not_forced (fun s f => no (h k y b s a f b0 e)) e
  have := charZero_of_injective_ringHom hj
  have hol (m) : ∃ w, HolUpTo ℋ (P m) (cond m L ⊤).r ((F.map j).lay (cond m L ⊤) Q) w := by
    obtain ⟨hP, β, z, δ, e, me, inv, hz, g, cut⟩ := fr m
    have := g.hol hz hP (inv_eq_of_mul_eq_one_right inv ▸ me) cut
    rwa [Fintype.card_fin] at this
  exact ⟨K, inferInstance, c, j, ℋ, hj, v.closed, _, (fr true).1, n, hol true, _, hol false⟩

theorem Forms.Extends.analytic [CharZero Λ] {D : R.Setting p} {F : Forms D (E.𝔸 Λ)} {L Q} (h : F.Extends E L Q) :
    F.Analytic (Set.range (algebraMap (Iwasawa Λ G) _)) L Q :=
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective Λ (Iwasawa Λ G))
  have : CharZero (E.𝔸 Λ) := charZero_of_injective_algebraMap E.algebraMap_injective
  Forms.analytic_of_forced fun _ _ _ _ _ f b0 e => (f.exists_measure_of_dense E b0 e fun b n =>
    (h b n).imp fun _ k => ⟨k.1, fun m => k.2 (cond m L ⊤) (by cases m <;> simp)⟩).imp fun _ => Eq.symm

end ArtinSoluble.L.LagrangianBundles
