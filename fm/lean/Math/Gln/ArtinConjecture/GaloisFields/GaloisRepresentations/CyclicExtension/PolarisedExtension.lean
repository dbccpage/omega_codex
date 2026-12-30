import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.PushRepresentation
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r14_2
open ArtinGalois.ReciprocityTheoremAssembly
set_option maxHeartbeats 800000
variable {p : ℕ} [Fact p.Prime] {𝓦 : FamilySystem p}

theorem P_eq (𝔰 : CyclicExtensionSetting 𝓦) (t : (𝓦.Y 𝔰.i' 𝔰.k).T) :
    t ∈ 𝔰.a'.P ↔ (𝓦.bc 𝔰.h 𝔰.k).b t ∈ (𝓦.ax 𝔰.i 𝔰.k).P := by
  simp [AxOn.P, AxOn.red, RingHom.mem_ker, 𝔰.pull.1]

theorem K_le (hL : 𝓦.Laws) (𝔰 : CyclicExtensionSetting 𝓦) : (𝓦.D 𝔰.i').K.toSubgroup ≤ (𝓦.D 𝔰.i).K.toSubgroup := by
  intro g hg
  have h : g ∈ (𝓦.D 𝔰.i').K := hg
  rw [(hL.ext 𝔰.h).K] at h
  exact h.1

theorem place_notMem_badPlaces_both (hL : 𝓦.Laws) (𝔰 : CyclicExtensionSetting 𝓦) : 𝔰.z ∉ (𝓦.D 𝔰.i).pR ∧ 𝔰.z ∉ (𝓦.D 𝔰.i').pR := by
  have h1 : 𝔰.z ∉ pPlaces p := 𝔰.spl.1.2
  have h2 : 𝔰.z ∉ (𝓦.D 𝔰.i).R := fun h => ((𝓦.D 𝔰.i).R_deep _ h).1 𝔰.spl.1.1
  refine ⟨fun h => h.elim h1 h2, fun h => h.elim h1 fun h' => h2 ?_⟩
  rwa [(hL.ext 𝔰.h).R] at h'

theorem noeth (hA : Alg) (i : 𝓦.I) (k : 𝓦.Kf) : IsNoetherianRing (𝓦.Y i k).T :=
  (ArtinGaloisProofs.FrameExistenceUniqueness.cnl_of_cover hA.2.2.1 hA.2.2.2.1 p (𝓦.cf k).O (𝓦.m i) _ (𝓦.Y i k).cover).1

theorem bh_comp_gamma_eq_bh (hA : Alg) (𝔰 : CyclicExtensionSetting 𝓦) : 𝔰.bh.comp 𝔰.γh = 𝔰.bh := by
  have hB : HatBasic := hA.2.2.1
  have := noeth hA 𝔰.i 𝔰.k
  have := noeth hA 𝔰.i' 𝔰.k
  obtain ⟨hC, -, hu, -⟩ := hB (𝓦.Y 𝔰.i 𝔰.k).T (𝓦.ax 𝔰.i 𝔰.k).P
  obtain ⟨-, -, -, -, huniv, -⟩ := hB (𝓦.Y 𝔰.i' 𝔰.k).T 𝔰.a'.P
  let g : (𝓦.Y 𝔰.i' 𝔰.k).T →+* Hat (𝓦.ax 𝔰.i 𝔰.k).P := (toHat (𝓦.ax 𝔰.i 𝔰.k).P).comp (𝓦.bc 𝔰.h 𝔰.k).b
  have hg : ∀ a, IsUnit (g a) ↔ a ∉ 𝔰.a'.P := fun a => by
    rw [RingHom.comp_apply, hu, P_eq 𝔰]
  refine (huniv _ hC g hg).unique ⟨?_, fun a => ?_⟩ ⟨𝔰.hbh.1, 𝔰.hbh.2⟩
  · have := 𝔰.hbh.1
    have := 𝔰.hγ.1
    exact RingHom.isLocalHom_comp _ _
  · rw [RingHom.comp_apply, 𝔰.hγ.2, 𝔰.hbh.2]
    exact congrArg _ (𝔰.gam.inv a)

theorem charZero_K (hA : Alg) (𝔰 : CyclicExtensionSetting 𝓦) : CharZero 𝔰.Φ.𝕂 := by
  obtain ⟨hd, -, -, -, hinj⟩ := (𝓦.Y 𝔰.i 𝔰.k).cover
  have := noeth hA 𝔰.i 𝔰.k
  have h1 : Function.Injective (toHat (𝓦.ax 𝔰.i 𝔰.k).P) :=
    (hA.2.2.1 (𝓦.Y 𝔰.i 𝔰.k).T (𝓦.ax 𝔰.i 𝔰.k).P).2.1 hd
  have h2 : Function.Injective (MvPowerSeries.C : (𝓦.cf 𝔰.k).O → WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) :=
    Function.LeftInverse.injective (g := MvPowerSeries.constantCoeff) fun o => MvPowerSeries.constantCoeff_C o
  exact charZero_of_injective_ringHom (f := 𝔰.Φ.e.comp ((toHat (𝓦.ax 𝔰.i 𝔰.k).P).comp
    ((algebraMap _ _).comp MvPowerSeries.C))) (𝔰.Φ.inj.comp (h1.comp (hinj.comp h2)))

theorem exists_hat (hA : Alg) (hr : CompletedRepresentationExists) (hL : 𝓦.Laws) (𝔰 : CyclicExtensionSetting 𝓦) :
    ∃ r : MatRep (𝓦.D 𝔰.i).GK (ZMod p) (Hat (𝓦.ax 𝔰.i 𝔰.k).P), 𝔰.IsPolarisedExtension 𝔰.bh r ∧ r 𝔰.τ = 1 := by
  obtain ⟨ρh, hρ⟩ := hr hA p _ _ _ _ _ _ (𝓦.ax 𝔰.i 𝔰.k) (hL.lev _ _) (hL.r01 _ _)
  have := noeth hA 𝔰.i 𝔰.k
  obtain ⟨-, hl, -⟩ := (hA.2.2.1 (𝓦.Y 𝔰.i 𝔰.k).T (𝓦.ax 𝔰.i 𝔰.k).P).1
  let ι := Subgroup.inclusion (K_le hL 𝔰)
  let s : (𝓦.D 𝔰.i').GK →* Matrix (ZMod p) (ZMod p) (Hat (𝓦.ax 𝔰.i 𝔰.k).P) := ρh.comp ι
  let s' := push 𝔰.bh 𝔰.r'
  have htr : ∀ g, (s g).trace = (s' g).trace := by
    intro g
    have e1 : (s g).trace = _ := trace_eq _ ρh _ hρ.det (ι g)
    have e2 := trace_eq _ 𝔰.r' _ 𝔰.hr'.det g
    rw [e1]
    show _ = ((𝔰.r' g).map 𝔰.bh).trace
    rw [← AddMonoidHom.map_trace, e2, 𝔰.hbh.2]
    refine congrArg _ ?_
    simp only [Det.trace, map_neg, neg_inj]
    rw [← hL.rho 𝔰.h 𝔰.k g (ι g) rfl, Polynomial.coeff_map]
  have hs' : Spans s' := spans_push _ _ 𝔰.hr'.spans
  have hs : Spans s := ArtinGaloisProofs.PolarisedExtension.spans_of_trace s' s hs' htr
  obtain ⟨x, hx, -⟩ := hA.2.2.2.2.2.2.1 _ _ _ s s' hs hs' htr
  refine ⟨cj x ρh, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g g' e
    have hg : g = ι g' := Subtype.ext e
    subst hg
    show x.val * s g' * x⁻¹.val = s' g'
    rw [hx g', mul_assoc, Units.mul_inv, mul_one]
  · intro g g' e
    show (x.val * ρh g' * x⁻¹.val).trace = (x.val * ρh g⁻¹ * x⁻¹.val).trace
    rw [Matrix.trace_units_conj, Matrix.trace_units_conj, trace_eq _ ρh _ hρ.det, trace_eq _ ρh _ hρ.det]
    simp only [Det.trace, (hL.r01 𝔰.i 𝔰.k).rho.pol g g' e]
  · intro g hg i j
    have e : cj x ρh g - 1 = x.val * (ρh g - 1) * x⁻¹.val := by
      show x.val * ρh g * x⁻¹.val - 1 = _
      simp [mul_sub, sub_mul]
    rw [e]
    exact nonunit_conj _ _ _ (hρ.red g hg) i j
  · show x.val * ρh 𝔰.τ * x⁻¹.val = 1
    rw [hρ.rep.unr 𝔰.τ ⟨𝔰.z, (place_notMem_badPlaces_both hL 𝔰).1, 𝔰.tau.1.1⟩, mul_one, Units.mul_inv]

theorem pow_mem_K (hL : 𝓦.Laws) (𝔰 : CyclicExtensionSetting 𝓦) :
    ((𝔰.τ : 𝔾 p) ^ p ^ 𝔰.n) ∈ (𝓦.D 𝔰.i').K.toSubgroup := by
  have h1 : ((𝔰.τ : 𝔾 p) ^ p ^ 𝔰.n) ∈ (𝓦.D 𝔰.i).K := pow_mem 𝔰.τ.2 _
  have h2 : ((𝔰.τ : 𝔾 p) ^ p ^ 𝔰.n) ∈ (𝓦.D 𝔰.i').F := by
    refine (𝔰.cuts.2 (⟨𝔰.τ, (𝓦.D 𝔰.i).K_le_F 𝔰.τ.2⟩ ^ p ^ 𝔰.n)).2 ?_
    rw [map_pow, 𝔰.gen, ← ofAdd_nsmul]
    simp
  show _ ∈ (𝓦.D 𝔰.i').K
  rw [(hL.ext 𝔰.h).K]
  exact ⟨h1, h2⟩

theorem pow_prime_pow_eq_one_of_extn (hL : 𝓦.Laws) (𝔰 : CyclicExtensionSetting 𝓦) {R : Type} [CommRing R] (f : Hat 𝔰.a'.P →+* R)
    (r : MatRep (𝓦.D 𝔰.i).GK (ZMod p) R) (h : 𝔰.IsPolarisedExtension f r) : r 𝔰.τ ^ p ^ 𝔰.n = 1 := by
  rw [← map_pow, h.res (𝔰.τ ^ p ^ 𝔰.n) ⟨_, pow_mem_K hL 𝔰⟩ rfl,
    𝔰.hr'.rep.unr _ ⟨𝔰.z, (place_notMem_badPlaces_both hL 𝔰).2, pow_mem 𝔰.tau.1.1 _⟩]
  simp

theorem extn_comp_push_of_isLocalHom (𝔰 : CyclicExtensionSetting 𝓦) {R S : Type} [CommRing R] [CommRing S] (f : Hat 𝔰.a'.P →+* R) (g : R →+* S)
    [IsLocalHom g] (r : MatRep (𝓦.D 𝔰.i).GK (ZMod p) R) (h : 𝔰.IsPolarisedExtension f r) : 𝔰.IsPolarisedExtension (g.comp f) (push g r) := by
  refine ⟨fun a b e => ?_, fun a b e => ?_, fun a ha i j => ?_⟩
  · rw [push_apply, h.res a b e, Matrix.map_map]; rfl
  · show ((r b).map g).trace = ((r a⁻¹).map g).trace
    rw [← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace, h.pol a b e]
  · have e : (push g r a - 1) i j = g ((r a - 1) i j) := by
      simp [Matrix.one_apply, apply_ite g]
    rw [e]
    exact fun hu => h.red a ha i j (IsUnit.of_map g _ hu)

end ArtinGaloisProofs.r14_2
