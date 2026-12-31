import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Symbols.PolarPartSymbol
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Symbols.ThinTubes
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
variable {ι X Y V : Type} [Fintype ι] [DecidableEq ι] {D : Disc p ι X} {E : Disc p ι Y}
theorem polar_map [Nonempty Y] {φ : X → Y} (h : D.IsAdic E φ) {ω : AlexanderSpanierDeRhamCochain p (Hol E)} (hω : (small 0).Closed (spec E) (Fintype.card ι) ω) :
    polar D (AlexanderSpanierDeRhamCochain.map (Hol.pull D E φ) ω) = D.pull E φ (polar E ω) :=
  polar_eq (CochainSymbols.Pol.map h fun _ => hasPolar_polar fun _ r0 => hω.closed_weighted_mono fun _ _ => ⟨le_rfl, r0.le⟩)

attribute [local irreducible] Pt.nullForms Pt.analyticForms Pt.smallForms AlexanderSpanierCochain₃.loc

section
open CochainSymbols
variable [TopologicalSpace V] {z : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]} {u w : X → ℂ_[p]} (h : D.FractionHypotheses z v Ψ u w)
  {g : Pt p (Hol D) → ℂ_[p]} (hg : IsTube (spec D) (fun i => Hol.mk D (z i)) (cpt D ∘ v) Ψ g)
include h hg

theorem hasPolar_frac {ε : ℝ} {r : ι → ℝ} (e0 : 0 < ε) (r0 : ∀ i, 0 < r i)
    (H : ∀ x ∈ spec D, (∀ i, x (Hol.mk D (z i)) ≤ r i) → (∀ᶠ y in 𝓝 x, g y = g x) ∧ (g x ≠ 0 → ε < x (Hol.mk D w))) : ∀ s > 0,
    HasPolar D s (AlexanderSpanierDeRhamCochain.var (Hol.mk D u) * AlexanderSpanierDeRhamCochain.inv ε (Hol.mk D w) * (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.symbol r fun i => Hol.mk D (z i))) (D.frac z v Ψ u w) := by
  obtain ⟨e, f, hf, ⟨he, ⟨s, hs⟩, -⟩, ev, hu, -, -, P, k, A, hP, hA, k1, kA, eP, eq⟩ := h.isFrac
  obtain ⟨e, rfl⟩ := CochainSymbols.lift he; obtain ⟨f, rfl⟩ := CochainSymbols.lift hf; obtain ⟨u, rfl⟩ := CochainSymbols.lift h.num; obtain ⟨w, rfl⟩ := CochainSymbols.lift h.den
  obtain ⟨k, rfl⟩ := CochainSymbols.lift (D := D) (f := k) (by simpa using add_mem (Disc.ReciprocityFractions.toHol k1 (Div.sys_hol hP)) (one_mem _))
  obtain ⟨z, rfl⟩ := lifts h.zeros.mem; obtain ⟨P, rfl⟩ := lifts (Div.sys_hol hP); obtain ⟨B, b1, b2⟩ := CochainSymbols.liftM hA
  have zs := zeros_eq h.zeros
  rw [eq, b1, ← map_mul CochainSymbols.val, ← map_mul CochainSymbols.val]
  simp only [Function.comp_apply, mk_val] at hg H zs ⊢
  obtain ⟨K, sK, cK, hK⟩ := hg.supp
  obtain ⟨φ, κ, m, G, o, hκ, n⟩ := exists_div r0 e0 hg.finite sK cK hK H
  obtain ⟨K, sK, cK, hK⟩ := tube_compact hP one_half_lt_one
  have main := CochainSymbols.frac (h := k) (e := e) (f := f) (u := u) (w := w) (A := B) (s := s) (z := z) sK cK hK (CochainSymbols.mem_span k1)
    (val_inj.comp_left ((funext kA).trans (b2 z)).symm) (fun i => CochainSymbols.mem_span (eP i)) (CochainSymbols.mem_span hs (by ext; simp)) (CochainSymbols.mem_span hu) hg.finite G
    fun x hx z => ⟨hg.const x hx z, fun c hc => by
      obtain ⟨a, rfl⟩ := zs.le ⟨hx, z⟩
      rw [hg.eq, ← ev]; exact eq_of_norm_sub_eq_zero hc, hκ x hx fun i => (z i).trans_le (r0 i).le⟩
  obtain ⟨t, main, o', t0, t1⟩ := (main.and ((eventually_ok_of_mem_good G).and (Ioo_mem_nhdsGT one_pos))).exists
  have l := radii (fun _ => t0) (fun _ => one_half_pos) (ok_tube_of_isSys hP t1) (ok_tube_of_isSys hP one_half_lt_one) (e * f * B.det)
  replace l := Submodule.add_mem _ (Submodule.add_mem _ (radii r0 (fun _ => t0) o o' u) main) l
  rw [one_mul, one_mul, sub_add_sub_cancel, sub_add_sub_cancel] at l
  have m := (m.mul (rep_symb p r0 z) (zero_add _)).smul u
  refine Pol.limit fun s s0 => ⟨_, _, (has_sys hP _).pol m l, exact_null (sub_mem ?_ m.1) fun x hx => AlexanderSpanierDeRhamCochain.small_of_null ?_, by rwa [sub_self, norm_zero]⟩
  · rw [show (Fintype.card ι : ℤ) = 0 + 0 + (0 + Fintype.card ι) by simp]
    exact AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) (AlexanderSpanierDeRhamCochain.deg_fn _)) (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_step hg.finite) (rep_symb p r0 z).1)
  · simpa only [sub_mul, mul_sub, mul_assoc] using AlexanderSpanierDeRhamCochain.mul_null (AlexanderSpanierDeRhamCochain.var u) (n x hx)

theorem CochainSymbols.small_radii : ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ spec D, (∀ i, x (Hol.mk D (z i)) ≤ δ) → (∀ᶠ y in 𝓝 x, g y = g x) ∧ (g x ≠ 0 → δ < x (Hol.mk D w)) := by
  obtain ⟨K, sK, cK, hK⟩ := hg.supp
  have a := shrink (O := {x | ∀ᶠ y in 𝓝 x, g y = g x}) cK fun x k z =>
    (hg.const x (sK k) z).eventually_nhds.mono fun _ h => h.mono fun _ e => e.trans h.self_of_nhds.symm
  have b := shrink (z := Option.elim' (Hol.mk D w) fun i => Hol.mk D (z i)) (O := {x | g x = 0}) cK fun x k e =>
    (hg.const x (sK k) fun i => e (some i)).mono fun _ q => q.trans (by
      obtain ⟨a, rfl⟩ := (zeros_eq h.zeros).le ⟨sK k, fun i => e (some i)⟩
      rw [hg.eq]; exact not_imp_not.1 (h.ne a) ((Hol.ev_mk h.den _).symm.trans (norm_eq_zero.1 (e none))))
  filter_upwards [a, b] with δ a b x hx t
  by_cases k : x ∈ K
  · exact ⟨a x k t, fun n => not_le.1 fun l => n (b x k (Option.forall.2 ⟨l, t⟩))⟩
  · rw [(hK x ⟨hx, k⟩).eq_of_nhds]; exact ⟨hK x ⟨hx, k⟩, absurd rfl⟩
end

theorem polar_frac [TopologicalSpace V] {z : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]} {u w : X → ℂ_[p]} (h : D.FractionHypotheses z v Ψ u w)
    {g} (hg : IsTube (spec D) (fun i => Hol.mk D (z i)) (cpt D ∘ v) Ψ g) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ r : ι → ℝ, (∀ i, r i ∈ Set.Ioo 0 δ) →
      polar D (AlexanderSpanierDeRhamCochain.var (Hol.mk D u) * AlexanderSpanierDeRhamCochain.inv ε (Hol.mk D w) * (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.symbol r fun i => Hol.mk D (z i))) = D.frac z v Ψ u w :=
  let ⟨δ, H, d0⟩ := ((CochainSymbols.small_radii h hg).and self_mem_nhdsWithin).exists
  ⟨δ, d0, fun _ e _ r => polar_eq (hasPolar_frac h hg e.1 (fun i => (r i).1) fun x hx t =>
    (H x hx fun i => (t i).trans (r i).2.le).imp_right fun h n => e.2.trans (h n))⟩
end ArtinSoluble.L.BerkovichSpaces
