import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Product
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.IsogenyClass
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Contact
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Lift

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology
open Transfer hiding PeriodMap
open Siegel (HasPeriod)
open scoped Pointwise Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ}
  {A A' : Transfer.PeriodMap p F} {U : Set (Point F)} {P : PeriodMap (ComplexPoint ι A.X A.t) A.genus}

namespace Product
variable {s s' b : F}

variable (ι A) in
def periodsOn (s b : F) : Set (Pt A.genus) :=
  {τ | ∃ x : ComplexPoint ι ⊤ A.t, x.InChart s ∧ x b ≠ 0 ∧ ∃ u, HasPeriod (ι ∘ A.ψ) (fun y => x (A.θ y / s)) τ u}

theorem thetaNull_ne_zero {K : Type} [Field K] (hs : s ∈ A.t) {v : F → K} (hv : v 1 = 1) :
    (fun y => v (A.θ y / s)) ≠ 0 :=
  Function.ne_iff.2 <| (A.subset_range hs).imp fun y e => by simp [e, A.isLinearSystem.ne_zero hs, hv]

variable (ι A) in
theorem exists_period (z : Point F) :
    ∃ τ u, ∀ s, z.InChart A.t s → HasPeriod (ι ∘ A.ψ) (ι ∘ fun y => z (A.θ y / s)) τ u := by
  obtain ⟨s₀, h₀⟩ := A.isLinearSystem.exists_inChart z
  obtain ⟨hm, h⟩ := A.isThetaNull z s₀ h₀
  obtain ⟨τ, u, hτ, hu, κ, e⟩ := h ι
  refine ⟨τ, u, fun s hs => ⟨hτ, hu, ι (z (s₀ / s)) * κ, fun y => ?_⟩⟩
  rw [mul_assoc, ← e, ← map_mul, ← z.value_mul (hs.2 _ h₀.1) (hm y),
    div_mul_div_cancel₀' (A.isLinearSystem.ne_zero h₀.1)]
  rfl

theorem isIntegral_aeval (hs : s ∈ A.t) :
    (MvPolynomial.aeval (R := Qbar) fun y => (⟨_, A.θ_mem s hs y⟩ : chart ⊤ A.t s)).toRingHom.IsIntegral := by
  intro f
  let φ := (chart ⊤ A.t s).val.comp (MvPolynomial.aeval fun y => ⟨_, A.θ_mem s hs y⟩)
  have hle : Algebra.adjoin Qbar ((· / s) '' A.t) ≤ φ.range :=
    Algebra.adjoin_le (Set.forall_mem_image.2 fun _ ha => (A.subset_range ha).elim fun y e => ⟨.X y, by simp [φ, e]⟩)
  obtain ⟨Q, hQ, h₀⟩ := (mem_chart.1 f.2).2
  obtain ⟨R, e, -, hR⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := φ.toRingHom)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by rw [Polynomial.coeff_map]; exact hle (Q.coeff n).2)
    (hQ.map (algebraMap (Algebra.adjoin Qbar ((· / s) '' A.t)) F))
  rw [← Polynomial.eval_map, ← e, Polynomial.eval_map] at h₀
  exact ⟨R, hR, Subtype.ext ((R.hom_eval₂ _ (chart ⊤ A.t s).val.toRingHom f).trans h₀)⟩

section
variable (I : OrbitInputs) (faltings : Siegel.Faltings p (Fin A.genus) (Fin A.genus))
include I faltings

theorem finite_values (hs : s ∈ A.t) (hb : b ∈ chart ⊤ A.t s)
    (hno : ∀ 𝔩 τ, Nor 𝔩 τ → periodsOn ι A s b ∈ 𝓝[ws 𝔩 τ] τ → md 𝔩 τ = 0) (z : Point F) (f : chart ⊤ A.t s) :
    {v | ∃ z' : Point F, z' f = v ∧ z'.InChart A.t s ∧ z' b ≠ 0 ∧ A.SameRepresentation z z'}.Finite := by
  obtain ⟨y₀, hy₀⟩ := A.subset_range hs
  obtain ⟨τ, u, hτ⟩ := exists_period ι A z
  obtain ⟨s₀, h₀⟩ := A.isLinearSystem.exists_inChart z
  refine ((Orbits.finite_values I ι (ι ∘ A.ψ) (isIntegral_aeval hs) (y₀ := y₀) (h := ⟨b, hb⟩)
    (Subtype.ext ((div_eq_one_iff_eq (A.isLinearSystem.ne_zero hs)).2 hy₀))
    (fun 𝔩 τ hn h => hno 𝔩 τ hn (h.mono ?_)) (hτ s₀ h₀).mem f).preimage ι.injective.injOn).subset ?_
  · rintro σ ⟨φ, hφ, hφb, u, hu⟩
    obtain ⟨x, ⟨hx, e⟩, -⟩ := ComplexPoint.existsUnique_of_hom (A.isLinearSystem.mono le_top) hs φ hφ
    exact ⟨x, hx, (e ⟨b, hb⟩).trans_ne hφb, u, by simpa only [Function.comp_def, ← e] using hu⟩
  · rintro _ ⟨z', rfl, hz', hb', s₁, s₂, ρ, h₁, h₂, hρ₁, hρ₂⟩
    obtain ⟨τ', u', hτ'⟩ := exists_period ι A z'
    exact ⟨ι.comp (z'.eval _ hz'.chart_le).toRingHom, rfl, fun c => congrArg ι (z'.value_algebraMap c),
      (map_ne_zero ι).2 hb', τ', Orbits.mem_quotients_of_isTateRepresentation faltings
        (thetaNull_ne_zero h₁.1 z.value_one) (thetaNull_ne_zero h₂.1 z'.value_one) (hτ _ h₁) (hτ' _ h₂) hρ₁ hρ₂,
      u', hτ' s hz'⟩

theorem finiteClasses (h : ∀ z ∈ U, ∃ s, z.InChart A.t s ∧ ∃ b ∈ chart A.X A.t s, z b ≠ 0 ∧
    ∀ 𝔩 τ, Nor 𝔩 τ → periodsOn ι A s b ∈ 𝓝[ws 𝔩 τ] τ → md 𝔩 τ = 0) : A.FiniteClasses U := by
  classical
  intro z _
  have ht := A.isLinearSystem
  have := ht.finite.to_subtype
  choose s hs b hb h₀ hno using fun z : U => h z z.2
  obtain ⟨C, hC⟩ := Point.exists_finset_cover ht A.fg (fun x => insert (b x)⁻¹ ((· / s x) '' A.t))
    (fun _ => Set.toFinite _) fun x => Set.insert_subset (Point.inv_mem_stalk ((hs x).mem_stalk (hb x)) (h₀ x))
      (Set.forall_mem_image.2 fun _ ha => (hs x).mem_stalk (div_mem_chart ht (hs x).1 ha))
  have hfin (x : U) := Set.Finite.pi' fun a : A.t => finite_values I faltings (hs x).1 (chart_mono le_top (hb x))
    (hno x) z ⟨_, div_mem_chart (ht.mono le_top) (hs x).1 a.2⟩
  choose T hT using fun x (v : A.t → Qbar) =>
    Point.exists_finset_of_values ht.finite A.fg (s x) fun a => if h : a ∈ A.t then v ⟨a, h⟩ else 0
  refine ⟨C.biUnion fun x => (hfin x).toFinset.biUnion (T x), fun z' hz' hρ => ?_⟩
  obtain ⟨x, hx, hsub⟩ := hC z' hz'
  have hs' : z'.InChart A.t (s x) := ⟨(hs x).1, fun a ha => Point.mem_ring_of_mem_stalk (hsub (.inr ⟨a, ha, rfl⟩))⟩
  have hb' : z' (b x) ≠ 0 := z'.value_ne_zero_iff.2
    ⟨x.1.ne_zero_of_value_ne_zero (h₀ x), hs'.chart_le (hb x), Point.mem_ring_of_mem_stalk (hsub (.inl rfl))⟩
  obtain ⟨w, hw, e⟩ := hT x (fun a => z' (a / s x)) z' hs' fun a ha => by simp [ha]
  exact ⟨w, Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2
    ⟨_, (hfin x).mem_toFinset.2 fun a => ⟨z', rfl, hs', hb', hρ⟩, hw⟩⟩, e⟩

end

variable {P' : PeriodMap (ComplexPoint ι A'.X A'.t) A'.genus} {π : ComplexPoint ι A'.X A'.t → ComplexPoint ι A.X A.t}

theorem isHolomorphic (hP : IsAnalytification A P) (hP' : IsAnalytification A' P')
    (hπ : ∀ x, ComplexPoint.LiesOver x (π x)) : PeriodMap.IsHolomorphic P P' π := by
  have hc := ComplexPoint.continuous_of_liesOver A.isLinearSystem hπ
  refine ⟨hc, fun x f hf => ?_⟩
  obtain ⟨m, a, G, ha, hG, e⟩ := hP.exists_analyticAt _ f hf
  obtain ⟨τ, hτ⟩ := P'.immersion x
  choose H hH e' using fun i => (hP'.holomorphicAt x _ (hπ x _ (ha i)).1).exists_eq hτ
  have key : ∀ᶠ y in 𝓝 x, ∀ i, π y (a i) = H i (τ y) := eventually_all.2 fun i => by
    filter_upwards [e' i, ((ComplexPoint.isOpen_mem_ring (a i)).preimage hc).mem_nhds (ha i)] with y h₁ h₂
    exact (hπ y _ h₂).2.symm.trans h₁
  refine ⟨τ, _, hτ, hG.comp_of_eq (AnalyticAt.pi hH) (funext key.self_of_nhds).symm, ?_⟩
  filter_upwards [key, (hc.tendsto x).eventually e] with y h₁ h₂
  exact h₂.trans (congrArg G (funext h₁))

theorem exists_hasPeriod (hP : IsAnalytification A P) {t : Set F} (ht : IsLinearSystem ⊤ t)
    (h : ∀ z : Point F, z.stalk ⊤ A.t ⊆ z.stalk ⊤ t) {x : ComplexPoint ι ⊤ t} (hs : s ∈ A.t)
    (hx : chart ⊤ A.t s ≤ x.ring) : ∃ y : ComplexPoint ι A.X A.t, x.LiesOver y ∧ y.InChart s ∧
      ∃ τ ∈ P.periods y, ∃ u, HasPeriod (ι ∘ A.ψ) (fun v => x (A.θ v / s)) τ u := by
  have ht' := A.isLinearSystem.mono le_top
  obtain ⟨x', h₁, -⟩ := x.existsUnique_liesOver ht' ht h
  obtain ⟨y, h₂, -⟩ := x'.existsUnique_liesOver A.isLinearSystem ht' fun _ => Point.stalk_mono le_top
  have hx' := (h₁.inChart_iff ht').2 ⟨hs, fun _ ha => hx (div_mem_chart ht' hs ha)⟩
  obtain ⟨τ, hτ : P.IsBranch y τ⟩ := P.immersion y
  refine ⟨y, h₁.trans h₂, (h₂.inChart_congr A.isLinearSystem le_top).1 hx', _, hτ.mem, ?_⟩
  simpa only [fun v => (h₁ _ (hx'.2 (A.θ_mem s hs v))).2] using hP.hasPeriod x' y s h₂ hx' _ hτ.mem

theorem exists_mem_orb (T : ThetaInputs p) (hP : IsAnalytification A P) (hP' : IsAnalytification A' P')
    (hπ : ∀ x, ComplexPoint.LiesOver x (π x)) {h : IsAbove A' A} {hψ : A'.ψ = A.ψ} (hs : s ∈ A.t) (hs' : s' ∈ A'.t)
    (hb : b ∈ chart A.X A.t s) {σ : Pt (A.genus + A'.genus)} (hσ : σ ∈ periodsOn ι (h.prod hψ) (s * s') b) :
    ∃ y, (π y).InChart s ∧ π y b ≠ 0 ∧ σ ∈ orb ⊤ ((isHolomorphic hP hP' hπ).prod.periods y) := by
  obtain ⟨x, hx, h₀, u, hu⟩ := hσ
  have ht := h.isLinearSystem
  have ht' := A'.isLinearSystem
  have htop := (h.prod hψ).isLinearSystem.mono le_top
  have hle := (chart_left_le ht ht' hs hs').trans hx.2
  have hle' := (chart_right_le ht ht' hs hs').trans hx.2
  obtain ⟨y, hy, hys, τ, hτ, v, hv⟩ := exists_hasPeriod hP htop (stalk_left_subset ht ht') hs hle
  obtain ⟨y', hy', -, τ', hτ', v', hv'⟩ := exists_hasPeriod hP' htop (stalk_right_subset ht ht') hs' hle'
  obtain rfl := hy.unique A.isLinearSystem (hy'.trans (hπ y'))
  rw [show ι ∘ A'.ψ = ι ∘ A.ψ by rw [hψ]] at hv'
  have hsum := hasPeriod_mul hv hv'
  simp only [← x.value_mul _ (hle (A.θ_mem s hs _)) _ (hle' (A'.θ_mem s' hs' _)), div_mul_div_comm] at hsum
  obtain ⟨γ, -, e, -⟩ := Markings.exists_act_of_hasPeriod T (thetaNull_ne_zero hx.1 x.value_one) hsum hu
  exact ⟨y', hys, (hy b (hys.2 hb)).2 ▸ h₀, γ, trivial, _, ⟨τ, hτ, τ', hτ', rfl⟩, e⟩

end Product

open Product in
theorem IsInterior.exists_finiteClasses (I : OrbitInputs) (T : ThetaInputs p)
    (faltings : ∀ n, Siegel.Faltings p (Fin n) (Fin n)) (hU : IsInterior A U) (hP : IsAnalytification (ι := ι) A P)
    (hno : P.NoExtremalDisc (complexPoints ι A.X A.t U)) :
    ∃ S : Finset F, ∀ A' (h : IsAbove A' A) hψ, (S : Set F) ⊆ A'.X → (h.prod hψ).FiniteClasses U := by
  have ht := A.isLinearSystem
  have := ComplexPoint.compactSpace (ι := ι) ht
  obtain ⟨_, O, f, hf, hram⟩ := hU.exists_boundaryEquations hP
  obtain ⟨N, hN⟩ := hf.noWeaklySpecial boundedContact compactLift hno
  refine (hram N).imp fun S hS A' h hψ hSA => ?_
  have ht' := A'.isLinearSystem
  have := ComplexPoint.compactSpace (ι := ι) ht'
  have := ComplexPoint.t2Space (ι := ι) ht'
  obtain ⟨P', hP'⟩ := exists_isAnalytification T ι A'
  choose π hπ using fun x : ComplexPoint ι A'.X A'.t =>
    (x.existsUnique_liesOver ht ht' fun z => (Point.stalk_mono h.le).trans (h.stalk_eq z).ge).exists
  have hws := hN _ _ P' π (isHolomorphic hP hP' hπ)
    (fun y => (y.finite_liesOver ht ht' h.le A'.fg h.stalk_eq).countable.mono fun x (e : π x = y) => e ▸ hπ x)
    (hS A' P' π h hSA hP' hπ)
  refine finiteClasses (ι := ι) I (faltings _) fun z hz => ?_
  obtain ⟨s, hs, b, hb, h₀, hbU⟩ := hU.isOpen z hz
  obtain ⟨s', hs'⟩ := ht'.exists_inChart z
  refine ⟨_, hs.mul hs', b, chart_left_le h.isLinearSystem ht' hs.1 hs'.1 (chart_mono h.le hb), h₀,
    fun 𝔩 τ hn hper => hws 𝔩 τ hn (mem_of_superset hper fun σ hσ => ?_)⟩
  obtain ⟨y, hy, hyb, hσ⟩ := exists_mem_orb T hP hP' hπ hs.1 hs'.1 hb hσ
  exact ⟨y, (Ramification.mem_complexPoints_iff ht hU.isOpen hy).2
    ⟨⟨b, hb⟩, Ramification.mem_boundaryIdeal.2 fun z hz => not_imp_comm.1 (hbU z hz), hyb⟩, hσ⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke
