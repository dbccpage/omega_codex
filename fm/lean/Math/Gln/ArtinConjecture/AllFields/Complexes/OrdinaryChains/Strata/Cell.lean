import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.LocallyClosedSections
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.RadicalOrbit
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.Annihilators
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Function Filter Topology Set
namespace ArtinAllFields.Cx.FlagStrata
open Ch Sys Lc Ind
variable {p g : ℕ} [Fact p.Prime] {R G P Q T Γ I : Type} [CommRing R] [Algebra ℤ_[p] R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [SigmaCompactSpace P] {H : Subgroup G} [IsClosed (H : Set G)]
  [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]

structure IsPar (χ : H →* Rˣ) (ν : P →* G) (lev : P →* P) (n : AddChar Q P) (pr : P → Q) (Λ : AddSubgroup Q) : Prop where
  cν : Continuous ν
  continuousLevi : Continuous lev
  cn : Continuous n
  cpr : Continuous pr
  lev_lev : ∀ x, lev (lev x) = lev x
  lev_mem : ∀ x, ν x ∈ H → ν (lev x) ∈ H
  lev_n : ∀ q, lev (n q) = 1
  proj_section_eq : ∀ q, pr (n q) = q
  projMul : ∀ x y, lev x = 1 → lev y = 1 → pr (x * y) = pr x + pr y
  mem : ∀ x, lev x = 1 → (ν x ∈ H ↔ pr x ∈ Λ)
  triv : ∀ x, lev x = 1 → ∀ h, χ ⟨ν x, h⟩ = 1
  compact : IsCompact (Λ : Set Q)

namespace IsPar
variable {χ : H →* Rˣ} {ν : P →* G} {lev : P →* P} {n : AddChar Q P} {pr : P → Q} {Λ : AddSubgroup Q} (B : IsPar χ ν lev n pr Λ) {x : P} {a : G}
include B

theorem pr_inv (h : lev x = 1) : pr x⁻¹ = -pr x :=
  eq_neg_of_add_eq_zero_left (by rw [← B.projMul _ _ (by simpa) h]; simpa using B.proj_section_eq 0)

theorem red (h : lev x = 1) (a) : ∃ k : H, χ k = 1 ∧ a * ν x = a * ν (n (pr x)) * k :=
  have e : lev ((n (pr x))⁻¹ * x) = 1 := by simp [h, B.lev_n]
  ⟨⟨_, (B.mem _ e).2 (by simp [B.projMul, B.pr_inv, B.lev_n, h, B.proj_section_eq])⟩, B.triv _ e _, by simp [mul_assoc]⟩

theorem exists_base (l : IsLocallyClosed (range fun x => (↑(a * ν x) : G ⧸ H))) : ∃ ρ : G ⧸ H → G ⧸ H, ContinuousOn ρ (range fun x => ↑(a * ν x)) ∧
    (∀ x, ρ ↑(a * ν x) = ν (lev x)) ∧ ∀ x y, ρ ↑(a * ν y) = ρ ↑(a * ν x) → ∃ q, (↑(a * ν x * ν (n q)) : G ⧸ H) = ↑(a * ν y) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : G ⧸ H → G ⧸ H, ∀ x, ρ ↑(a * ν x) = ν (lev x) :=
    ⟨_, FactorsThrough.extend_apply (f := fun x => (↑(a * ν x) : G ⧸ H)) (g := fun x => (ν (lev x) : G ⧸ H))
      (fun x y => by simpa [QuotientGroup.eq, mul_assoc] using B.lev_mem (x⁻¹ * y)) id⟩
  refine ⟨ρ, forall_mem_range.2 fun x => Tendsto.mono_left (tendsto_map' ?_) (open_orbit ν B.cν a l x), e, fun x y h => ?_⟩
  · simp only [comp_def, e]; exact (QuotientGroup.continuous_mk.comp (B.cν.comp B.continuousLevi)).tendsto x
  · obtain ⟨k, -, r⟩ := B.red (x := x⁻¹ * y * lev (y⁻¹ * x)) (by simp [B.lev_lev, mul_assoc]) (a * ν x)
    rw [e, e, QuotientGroup.eq] at h
    exact ⟨_, ((QuotientGroup.mk_mul_of_mem _ k.2).symm.trans (congrArg _ (r.symm.trans (by simp [mul_assoc])))).trans (QuotientGroup.mk_mul_of_mem _ h)⟩

variable [Group Γ] [MulAction Γ I] {ι : Γ →* G} {κ : Γ →* P} {U : ℕ → Subgroup G} {Z₀ Z : Set (G ⧸ H)} {𝒮 : Submodule R (G → R)}
  {e : Q →+ Fin g → ℚ_[p]} (F : Frame χ U Z₀ Z 𝒮) (ad : IsAdic p e) (tame : Λ ≤ e.ker) (nil : IsNilpotent (p : R))
  (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (s₀ : Stable Z₀ ι) (s : Stable Z ι) (conj : ∀ γ, ι γ = a * ν (κ γ) * a⁻¹)
  (l : IsLocallyClosed (range fun x => (↑(a * ν x) : G ⧸ H))) (le : Z \ Z₀ ⊆ range fun x => ↑(a * ν x))
include F ad tame nil free s₀ s conj l le

theorem fibres (div : Bijective fun γ : Γ => γ ^ p) (dense : ∀ x, x ∈ closure (range κ) ↔ lev x = 1) :
    (∀ x, IsDense p (fun γ => pr (x⁻¹ * κ γ * x)) ∧
      (cs I (secs Z₀ Z 𝒮) ι).IsMap (fibre R I fun γ => pr (x⁻¹ * κ γ * x)) id id fun f z => f (a * ν x * ν (n z.2))) ∧
    ∀ c, (∀ x, ∃ y, d y = (cs I (secs Z₀ Z 𝒮) ι).map (fibre R I fun γ => pr (x⁻¹ * κ γ * x)) id (fun f z => f (a * ν x * ν (n z.2))) c) → ∃ y, d y = c := by
  have := ad.t2; have := ad.compact; have := ad.countable
  have v := F.valid free s₀ s
  have one (γ) : lev (κ γ) = 1 := (dense _).1 (subset_closure ⟨γ, rfl⟩)
  have cl (x q) : n q ∈ closure (range fun γ => x⁻¹ * κ γ * x) := by
    simpa [mul_assoc] using map_mem_closure (f := (x⁻¹ * · * x)) (t := range fun γ => x⁻¹ * κ γ * x) (by fun_prop)
      ((dense (x * n q * x⁻¹)).2 (by simp [B.lev_n])) (forall_mem_range.2 fun γ => ⟨γ, rfl⟩)
  have de (x) : IsDense p fun γ => pr (x⁻¹ * κ γ * x) := ⟨div, fun γ δ => by rw [← B.projMul] <;> simp [one, mul_assoc],
    fun q => B.proj_section_eq q ▸ map_mem_closure B.cpr (cl x q) (forall_mem_range.2 fun γ => ⟨γ, rfl⟩)⟩
  have st {Z : Set (G ⧸ H)} (c : IsClosed Z) (s : Stable Z ι) (x q) (m : ↑(a * ν x) ∈ Z) : ↑(a * ν x * ν (n q)) ∈ Z :=
    (c.preimage (QuotientGroup.continuous_mk.comp (B.cν.const_mul (a * ν x)))).closure_subset_iff.2
      (forall_mem_range.2 fun γ => (s γ _).1 (by simpa [conj, mul_assoc] using m)) (cl x q)
  replace st {Z : Set (G ⧸ H)} (c : IsClosed Z) (s : Stable Z ι) (x q) : ↑(a * ν x * ν (n q)) ∈ Z ↔ ↑(a * ν x) ∈ Z :=
    ⟨by simpa [mul_assoc, n.map_neg_eq_inv] using st c s (x * n q) (-q), st c s x q⟩
  replace st (x q) : ↑(a * ν x * ν (n q)) ∈ Z \ Z₀ ↔ ↑(a * ν x) ∈ Z \ Z₀ := (st F.cl s x q).and (st F.cl₀ s₀ x q).not
  obtain ⟨ρ, cρ, hρ, fib⟩ := B.exists_base l
  replace cρ := cρ.mono le
  have mem (q) : ν (n q) ∈ H ↔ q ∈ Λ := by rw [B.mem _ (B.lev_n q), B.proj_section_eq]
  have res {x} (m : ↑(a * ν x) ∈ Z \ Z₀) (φ) :
      (∃ f ∈ secs Z₀ Z 𝒮, (fun q => f (a * ν x * ν (n q))) = φ) ↔ IsSch univ φ ∧ ∀ q, ∀ l ∈ Λ, φ (q + l) = φ q := by
    obtain ⟨C, c, e⟩ := continuousOn_iff_isClosed.1 cρ {ρ ↑(a * ν x)} isClosed_singleton
    simp only [← mem]
    refine F.restrict (ν.compAddChar n) (B.cν.comp B.cn) (by convert B.compact; exact Set.ext mem) (fun q => B.triv _ (B.lev_n q)) (a * ν x) c (.trans ?_ e) φ
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨?_, (st x q).2 m⟩) fun o k => ?_
    · simpa [B.lev_n, mul_assoc, hρ x] using hρ (x * n q)
    · obtain ⟨y, rfl⟩ := le k.2; exact fib x y k.1
  have m (x) : (cs I (secs Z₀ Z 𝒮) ι).IsMap (fibre R I fun γ => pr (x⁻¹ * κ γ * x)) id id fun f z => f (a * ν x * ν (n z.2)) := by
    refine ⟨fun _ _ => rfl, fun _ _ => .of_comb fun _ _ _ _ _ => rfl, fun γ _ _ f m => funext fun z => ?_, fun _ _ f m => mem_top.2 ?_,
      fun _ _ f _ (z : f = 0) _ _ => congrFun z _⟩
    · obtain ⟨k, t, r⟩ := B.red (x := (x⁻¹ * κ γ * x)⁻¹ * n z.2) (by simp [one, B.lev_n]) (a * ν x)
      apply_fun f at r
      rw [F.eqv m, t, one_smul, B.projMul _ _ (by simp [one]) (B.lev_n _), B.pr_inv (by simp [one]), B.proj_section_eq, neg_add_eq_sub] at r
      exact .trans (by simp [cs, conj, mul_assoc]) r
    by_cases k : ↑(a * ν x) ∈ Z \ Z₀
    · exact ((res k _).1 ⟨f, m, rfl⟩).1
    obtain ⟨C, le, -, h⟩ := F.supp m
    have (q : Q) : f (a * ν x * ν (n q)) = 0 := by_contra fun z => k ((st x q).1 (le ((h _).2 z)))
    simp only [this]; exact .zero
  refine ⟨fun x => ⟨de x, m x⟩, fun c h => F.bounds v cρ (fun γ b k => ?_) c fun o k => ?_⟩
  · obtain ⟨x, e⟩ := le k
    show ρ (ι γ • (b : G ⧸ H)) = _
    simpa [← e, conj, mul_assoc, one, hρ x] using hρ (κ γ * x)
  obtain ⟨x, rfl⟩ := le k
  have w := valid_fibre (R := R) free (de x)
  obtain ⟨y, e⟩ := lift_bound free (de x) nil ad tame B.compact (m x) (fun _ φ t =>
    ⟨by rintro ⟨f, m, rfl⟩ -; exact ((res k _).1 ⟨f, m, rfl⟩).2,
      fun i => ((res k _).2 ⟨mem_top.1 t, i ()⟩).imp fun f h => ⟨h.1, funext fun z => congrFun h.2 z.2⟩⟩) (h x).choose_spec
  refine ⟨y, Submodule.span_mono ?_ (((m x).ker v w).le (LinearMap.sub_mem_ker_iff.2 (e.symm.trans (((m x).isHom v w).comm y))))⟩
  refine fun _ ⟨s, f, m, z, e⟩ => ⟨s, f, m, fun b k r => ?_, e⟩
  obtain ⟨y, e⟩ := le k
  obtain ⟨q, h⟩ := fib x y ((congrArg ρ e).trans r)
  obtain ⟨C, -, -, c⟩ := F.supp m
  exact by_contra fun ne => (c _).1 (mem_of_eq_of_mem (h.trans e) ((c b).2 ne)) (z ((), q) trivial)

theorem main [T2Space P] [Group T] [DistribMulAction T Q] [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousSMul T Q]
    {ω : T →* ℤ_[p]} (ori : ∀ t : T, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom Q t) (ω t)) (proj : Module.Projective R (secs Z₀ Z 𝒮))
    (Δ : Subgroup Γ) (hΔ : Δ = (lev.comp κ).ker) [IsMulCommutative Δ] (div : Bijective fun γ : Δ => γ ^ p)
    (dense : ∀ x, lev x = 1 → x ∈ closure (range fun γ : Δ => κ γ)) {z : Γ} {ζ : P} (hz : lev (κ z) = ζ) (cen : ∀ x, ζ * lev x = lev x * ζ) {t : T}
    (ht : ∀ x, lev x = 1 → pr (ζ * x * ζ⁻¹) = t • pr x) (mζ : ν ζ ∈ H) {r : R} (hr : χ ⟨_, mζ⟩ * algebraMap _ R (ω t) * (r + 1) = 1) :
    r ∈ ann (cs I (secs Z₀ Z 𝒮) ι) := by
  have := ad.t2
  have N : Δ.Normal := hΔ ▸ inferInstance
  have one (γ : Δ) : lev (κ γ) = 1 := hΔ.le γ.2
  have v := F.valid free s₀ s
  have fr (γ : Δ) (i : I) (e : γ • i = i) : γ = 1 := Subtype.ext (free γ i e)
  have w : (cs I (secs Z₀ Z 𝒮) (ι.comp Δ.subtype)).Valid := v.res Δ.subtype Δ.subtype_injective
  obtain ⟨m, bd⟩ := B.fibres (ι := ι.comp Δ.subtype) (κ := κ.comp Δ.subtype) F ad tame nil fr (s₀ ·) (s ·) (conj ·) l le div fun x =>
    ⟨fun h => (isClosed_eq B.continuousLevi continuous_const).closure_subset_iff.2 (forall_mem_range.2 one) h, dense x⟩
  choose de m using m
  have hom (x) := (m x).isHom w (valid_fibre fr (de x))
  refine cover (g := g) v Δ (fun _ => rfl) (fun _ => proj) (fun k ne (c : (cs I (secs Z₀ Z 𝒮) (ι.comp Δ.subtype)).Ch) dg (cy : d c = 0) => bd c fun x =>
    (aff fr (de x) nil).exactAt ad ne _ (add_zero k ▸ (hom x).deg dg) (by rw [(hom x).comm, cy, map_zero])) ⟨z, fun γ => ?_, ?_⟩
  · exact QuotientGroup.eq.2 (hΔ.ge ((lev.comp κ).eq_iff.1 (show lev (κ (γ * z)) = lev (κ (z * γ)) by simp [hz, cen])))
  suffices ∀ E : Module.End R (cs I (secs Z₀ Z 𝒮) (ι.comp Δ.subtype)).Ch, (∀ s f, E (of _ s f) = of _ (s.map (z • ·)) fun b => f ((ι z)⁻¹ * b)) →
    ∀ c, d c = 0 → ∃ y, d y = E c - (r + 1) • c from this _ (v.deck_of Δ.subtype (by simpa) z)
  refine fun E hE c cy => bd _ fun x => ?_
  have lζ : lev ζ = ζ := hz ▸ B.lev_lev _
  obtain ⟨y, ly, hy⟩ : ∃ y, lev y = 1 ∧ κ z = x * y * ζ * x⁻¹ := ⟨x⁻¹ * (κ z * x) * ζ⁻¹, by simp [hz, cen, lζ], by group⟩
  obtain ⟨A, hA, sc⟩ := scalar (R := R) fr (de x) nil ad ori t (pr y) (π := (z • ·)) (q := MulAut.conjNormal z)
    (fun γ i => by simp [Subgroup.smul_def, mul_smul]) fun γ => by
      have o : lev (x⁻¹ * κ γ * x) = 1 := by simp [one]
      trans pr (y * (ζ * (x⁻¹ * κ γ * x) * ζ⁻¹) * y⁻¹)
      · simp [hy, mul_assoc]
      · rw [B.projMul _ _ (by simp [one, ly]) (by simpa), B.projMul _ _ ly (by simp [one]), B.pr_inv ly, ht _ o]; simp
  have k := fun s f => (m x).map_of (s := s) (a := f)
  have h := (hom x).comm c
  generalize Sys.map (cs I (secs Z₀ Z 𝒮) (ι.comp Δ.subtype)) (fibre R I fun γ => pr (x⁻¹ * κ.comp Δ.subtype γ * x)) _ _ = J at k h ⊢
  have : A ∘ₗ J = (χ ⟨_, mζ⟩).1 • J ∘ₗ E := hom_ext fun s ne f mf => by
    have mz : (fun b => f ((ι z)⁻¹ * b)) ∈ secs Z₀ Z 𝒮 := v.sub_act z s f mf
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hE, k _ _ mf, k _ _ mz, hA _ _ ((m x).sub s ne f mf),
      ← ((isCo_of _).lin _).smul _ _ (by exact (m x).sub s ne _ mz), List.map_id, List.map_id]
    refine congrArg _ (funext fun q => ?_)
    have o : lev (ζ⁻¹ * (y⁻¹ * n q.2) * ζ) = 1 := by simp [ly, B.lev_n]
    obtain ⟨k, tk, r⟩ := B.red o (a * ν x)
    apply_fun f at r
    rw [F.eqv mf, tk, one_smul, show pr _ = t⁻¹ • (q.2 - pr y) from eq_inv_smul_iff.2 ((ht _ o).symm.trans (by
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      rw [B.projMul _ _ (by simpa) (B.lev_n _), B.pr_inv ly, B.proj_section_eq, neg_add_eq_sub]))] at r
    exact r.symm.trans (.trans (by simp [conj, hy, mul_assoc]) (F.eqv mf ((ι z)⁻¹ * (a * ν x * ν (n q.2))) ⟨_, mζ⟩))
  obtain ⟨b, e⟩ := sc (J c) (by rw [h, cy, map_zero])
  use (r + 1) • b
  rw [d_smul, e, show A (J c) = (χ ⟨_, mζ⟩).1 • J (E c) from congr($this c), map_sub, map_smul]
  linear_combination (norm := module) hr • J (E c)

end ArtinAllFields.Cx.FlagStrata.IsPar
