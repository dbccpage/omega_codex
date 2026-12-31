import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.RootOfUnityCongruence₂
section occ
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} {M : Rp H} {N : Submodule ℂ M.Y}
theorem exists_character_vector_keeping_invariance (hs : LocA.Spl j1 p) (hN : IsIrreducibleSubrepresentation M N) {ρ : Rp G1} (ho : LocA.OccursAlong j1 M N ρ) (ad : SymplecticTransfer.Admis ρ.π) (K : Subgroup G1)
    (c : G1 → ℂ) {u} (u0 : u ≠ 0) (hu : ∀ k ∈ K, ρ.π k u = c k • u) {y} (yN : y ∈ N) (y0 : y ≠ 0) :
    ∃ z ∈ N, z ≠ 0 ∧ (∀ k ∈ K, M.π (j1 k) z = c k • z) ∧ ∀ g, p g = 1 → M.π g y = y → M.π g z = z := by
  let M' : Rp H := ⟨N, LocA.invariantSubrepresentation₂ M N hN.2.1⟩
  obtain ⟨Λ, L⟩ := UnitaryDescentAscent.lift (M := M') (i := j1) ⟨ho.2.1, LocalHarmonicAnalysis.schur_adm ad ho.2.1⟩
  obtain ⟨f, f0, fN, hf⟩ := ho.2.2
  have up : ∀ x, x ∈ UnitaryDescentAscent.up M' j1 (⊤ : Submodule ℂ ρ.Y) := by
    rcases (LocA.sub_irr M N hN).2 (UnitaryDescentAscent.up M' j1 (⊤ : Submodule ℂ ρ.Y)) (fun g x hx => by
      obtain ⟨a, b, hb, rfl⟩ := dec hs g
      refine UnitaryDescentAscent.up_le (X := (UnitaryDescentAscent.up M' j1 (⊤ : Submodule ℂ ρ.Y)).comap (M'.π (j1 a * b))) (fun f hf u _ => ?_) hx
      have := UnitaryDescentAscent.mem_up (D := ⊤) (j := M'.π b ∘ₗ f) (u := ρ.π a u) (fun a' y => by
        show M'.π b (f _) = M'.π _ (M'.π b (f y))
        rw [hf, cm hs _ hb]) trivial
      show M'.π (j1 a * b) (f u) ∈ UnitaryDescentAscent.up M' j1 (⊤ : Submodule ℂ ρ.Y)
      rw [map_mul, Module.End.mul_apply, cm hs _ hb, ← hf]
      exact this) with e | e
    · obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 f0
      have := UnitaryDescentAscent.mem_up (M := M') (i := j1) (D := ⊤) (j := f.codRestrict N fN) (fun a y => Subtype.ext (hf a y)) (u := u) trivial
      exact absurd (congrArg Subtype.val ((Submodule.eq_bot_iff _).1 e _ this)) hu
    · exact fun x => e.ge trivial
  obtain ⟨φ, hφ⟩ := L.ne (up ⟨y, yN⟩) (fun e => y0 (congrArg Subtype.val e)) u0
  refine ⟨_, (Λ (φ.smulRight u) ⟨y, yN⟩).2, fun e => hφ (Subtype.ext e), fun k hk => ?_, fun g g1 g2 => ?_⟩
  · have e : ρ.π k * φ.smulRight u = c k • φ.smulRight u := LinearMap.ext fun x => by simp [hu k hk, smul_comm (φ x)]
    have := L.act k _ (up (Λ (φ.smulRight u) ⟨y, yN⟩))
    rw [← Module.End.mul_apply, ← L.mul, e, map_smul] at this
    exact congrArg Subtype.val this.symm
  · have := L.comm (X := M'.π g) (fun a x => (cm hs a g1 x).symm) (φ.smulRight u) _ (up ⟨y, yN⟩)
    rw [show M'.π g ⟨y, yN⟩ = ⟨y, yN⟩ from Subtype.ext g2] at this
    exact congrArg Subtype.val this
end occ
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
  {S : Finset (Pl E)} (Sc : ∀ w ∈ S, cP w ∈ S)
include Sc
theorem character_constituent_decomposition (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) {l : AlgebraicWeight₂ A} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M)
    {w₀ w : Pl E} (hw₀ : cP w₀ ≠ w₀) (hw : cP w ≠ w) (U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (C : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ)
    (V : Subgroup (GLv (Fin (n + 1)) w₀)) (c : GLv (Fin (n + 1)) w₀ → ℂ)
    (J : Subgroup (GLv (Fin (n + 1)) w)) (d : GLv (Fin (n + 1)) w → ℂ)
    (h1 : ∀ g ∈ SphericalVectorFixers q S, g ∈ U ∧ C g = 1) (h2 : ∀ a ∈ V, jG q hw₀ a ∈ U ∧ C (jG q hw₀ a) = c a)
    (h3 : ∀ a ∈ J, jG q hw a ∈ U ∧ C (jG q hw a) = d a)
    (sc : ∀ ρ : Rp (GLv (Fin (n + 1)) w₀), ρ.Good → ∀ v, v ≠ 0 → (∀ u ∈ V, ρ.π u v = c u • v) → AutomorphicRepresentationsGL.SC ρ)
    (y : M.Y) (hr : ∀ u ∈ U, ∀ g, i y (g * u) = C u • i y g) : i y ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm rationalUnitaryInclusion l.ρ Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, (PP q M S w₀ b s ∧ ∃ ρ, IsSplitLocalComponent q M b.1 w ρ ∧ ∃ v, v ≠ 0 ∧ ∀ k ∈ J, ρ.π k v = d k • v) ∧
            ∀ x, TT (HeckeCosetImages q S x) Ψ = s x • Ψ} := by
  let D : Submodule ℂ M.Y :=
    { carrier := {z | ∀ u ∈ U, M.π u z = C u • z}
      add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk, smul_add]
      zero_mem' := fun k hk => by simp
      smul_mem' := fun c a ha k hk => by rw [map_smul, ha k hk, smul_comm] }
  have yD := (UnitaryDescentAscent.ss Sf.locallyProfinite_finAdelicUnitary hM).span_fn (Y := ⊤) (D := D) (fun _ _ _ => trivial)
    (fun f a z hz u hu => by rw [← a, hz u hu, map_smul])
    ⟨Submodule.mem_top (x := y), fun u hu => af.1 (funext fun g => by rw [af.2.2, hr u hu, map_smul]; rfl)⟩
  refine Submodule.mem_comap.1 ((iSup_le (a := Submodule.comap i _) fun N z hz => ?_) yD)
  by_cases z0 : z = 0
  · rw [z0]; exact zero_mem _
  have hN := N.2.1
  have zD : ∀ u ∈ U, M.π u z = C u • z := hz.2
  have fz : ∀ g ∈ SphericalVectorFixers q S, M.π g z = z := fun g hg => by rw [zD g (h1 g hg).1, (h1 g hg).2, one_smul]
  have : ∀ w, ∃ s, w ∉ (S : Set (Pl E)) → cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M N.1 w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = s := fun w => by
    by_cases h : w ∉ S ∧ cP w ≠ w
    · obtain ⟨ρ, a, v, v0, b⟩ := exists_local_eigenvector q h.2 hM hN hz.1 z0 (Kw w (n + 1)) (fun _ => 1) fun k hk => by
        rw [fz _ (jG_mem_US q Sc h.1 _ hk), one_smul]
      exact ⟨_, fun _ _ => ⟨ρ, a, ⟨v, v0, by simpa using b⟩, rfl⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose lam off using this
  have hk := hecke_eigenvalue_eq_satake₂ q Sc os hl lr af hN hz.1 fz off
  obtain ⟨ρ, a, v, v0, b⟩ := exists_local_eigenvector q hw₀ hM hN hz.1 z0 V c fun a ha => by rw [zD _ (h2 a ha).1, (h2 a ha).2]
  exact Submodule.subset_span ⟨(af.2.1 _).1 ⟨z, rfl⟩, fun e => z0 (af.1 (e.trans (map_zero i).symm)), (N.1, lam), _,
    ⟨⟨hN, ⟨z, hz.1, z0, fun g hg => fz g (.inr hg)⟩, ⟨ρ, a, sc ρ a.1 v v0 b⟩, off, fun x => ⟨(hk x).1, rfl⟩⟩,
      exists_local_eigenvector q hw hM hN hz.1 z0 J d fun a ha => by rw [zD _ (h3 a ha).1, (h3 a ha).2]⟩, fun x => (hk x).2⟩
end ModularityOverCMFields.RootOfUnityCongruence₂
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.RootOfUnityCongruence₂
def characterEigenSubgroup {H G1 V : Type} [Group H] [Group G1] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) (p : H →* G1)
    (J : Subgroup G1) (c : G1 → ℂ) (c1 : c 1 = 1) (cm : ∀ a ∈ J, ∀ b ∈ J, c (a * b) = c a * c b) (z : V) : Subgroup H where
  carrier := {g | p g ∈ J ∧ π g z = c (p g) • z}
  one_mem' := ⟨by simp, by simp [c1]⟩
  mul_mem' {a b} ha hb := ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1, by
    rw [map_mul, map_mul, Module.End.mul_apply, hb.2, map_smul, ha.2, cm _ ha.1 _ hb.1, smul_smul, mul_comm]⟩
  inv_mem' {a} ha := ⟨by rw [map_inv]; exact inv_mem ha.1, by
    have e : c (p a)⁻¹ * c (p a) = 1 := by rw [← cm _ (inv_mem ha.1) _ ha.1, inv_mul_cancel, c1]
    have : π a⁻¹ (π a z) = z := by rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [ha.2, map_smul] at this
    rw [map_inv p]
    conv_rhs => rw [← this, smul_smul, e, one_smul]⟩
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
  {S : Finset (Pl E)} (Sc : ∀ w ∈ S, cP w ∈ S)
include Sc
theorem lev (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (car : SupercuspidalForcingCharacters) (SA : SoftAt A) (hs : ∀ i a, A.sg i a = 1)
    (hinj : ∀ (u : Pl E) (b : UnitarySubgroupOfUnits 𝔅), pG q u (rationalUnitaryInclusion b) = 1 → b = 1) {l : AlgebraicWeight₂ A} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M)
    {p : ℕ} (pp : p.Prime) {w₀ w : Pl E} (h0 : w₀ ∈ ovP E p) (hw₀ : cP w₀ ≠ w₀) (wS₀ : w₀ ∈ S) (hw : cP w ≠ w) (wS : w ∈ S)
    (n1 : w ≠ w₀) (n2 : w ≠ cP w₀) (J J1 : Subgroup (GLv (Fin (n + 1)) w)) (JK : J ≤ Kw w (n + 1)) (J1J : J1 ≤ J)
    (oJ : IsOpen (J1 : Set (GLv (Fin (n + 1)) w))) (d : GLv (Fin (n + 1)) w → ℂ) (e : GLv (Fin (n + 1)) w → ZMod p)
    (de : ∀ a ∈ J1, d a = 1 ∧ e a = 0) (dm : ∀ a ∈ J, ∀ b ∈ J, d (a * b) = d a * d b) (em : ∀ a ∈ J, ∀ b ∈ J, e (a * b) = e a + e b)
    (z : M.Y) (z1 : ∀ k ∈ J, M.π (jG q hw k) z = d k • z) (z2 : ∀ g ∈ SphericalVectorFixers q S, M.π g z = z) :
    ∃ (U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (χ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ZMod p) (c : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ), (∀ u ∈ U, ∀ g, i z (g * u) = c u • i z g) ∧
      (∀ γ g, g⁻¹ * rationalUnitaryInclusion γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod p) ℂ, ψ ≠ 1 → ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ, (∀ γ g, Φ (rationalUnitaryInclusion γ * g) = l.ρ γ *ᵥ Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = (c u * ψ (χ u)) • Φ g) → Φ ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm rationalUnitaryInclusion l.ρ Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, (PP q M S w₀ b s ∧ ∃ ρ, IsSplitLocalComponent q M b.1 w ρ ∧ ∃ v, v ≠ 0 ∧ ∀ k ∈ J, ρ.π k v = (d k * ψ (e k)) • v) ∧
            ∀ x, TT (HeckeCosetImages q S x) Ψ = s x • Ψ} := by
  have sp := spl q hw₀
  have sw := spl q hw
  have oW : IsOpen (LocalHarmonicAnalysis.stab M.π z : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) := hM.1 z
  obtain ⟨m, hm⟩ := kmJ q os hw₀ (LocalHarmonicAnalysis.stab M.π z) oW
  obtain ⟨V, k, χ, kk, VK, oV, oχ, tf, sc⟩ := car os E w₀ (n + 1) p (max 1 m) n.succ_pos pp h0
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by have := le_max_left 1 m; omega)) (ZMod p)
  obtain ⟨c, hc⟩ : ∃ c : GLv (Fin (n + 1)) w₀ → ZMod p, ∀ a : V, c a = red (χ a).toAdd :=
    ⟨fun a => if h : a ∈ V then red (χ ⟨a, h⟩).toAdd else 0, fun a => dif_pos a.2⟩
  have c1 : c 1 = 0 := (hc 1).trans (by simp)
  have cm' : ∀ a ∈ V, ∀ b ∈ V, c (a * b) = c a + c b := fun a ha b hb => by
    have := hc (⟨a, ha⟩ * ⟨b, hb⟩)
    rwa [map_mul, toAdd_mul, map_add, ← hc, ← hc] at this
  obtain ⟨d1, e1⟩ := de 1 (one_mem _)
  have US1 : ∀ w ∈ S, cP w ≠ w → ∀ g ∈ SphericalVectorFixers q S, pG q w g = 1 := fun w wS hw g hg =>
    hg.elim (fun h => h.2 _ wS) fun h => sph_one q h hw
  let U := characterEigenSubgroup M.π (pG q w) J d d1 dm z ⊓ U1 q ⊓ V.comap (pG q w₀)
  have mU : ∀ g, pG q w g ∈ J → M.π g z = d (pG q w g) • z → g ∈ U1 q → pG q w₀ g ∈ V → g ∈ U := fun g a b c d => ⟨⟨⟨a, b⟩, c⟩, d⟩
  refine ⟨U, fun g => c (pG q w₀ g) + e (pG q w g), fun g => d (pG q w g), fun u hu g => ?_,
    fun γ g h => free q SA hs hinj tf γ g h.1.2 h.2, fun u hu v hv => ?_, fun ψ h1 Φ hl' hr => ?_⟩
  · rw [← af.2.2, hu.1.1.2, map_smul]; rfl
  · beta_reduce
    rw [map_mul, map_mul, cm' _ hu.2 _ hv.2, em _ hu.1.1.1 _ hv.1.1.1]
    ring
  beta_reduce at hr
  obtain ⟨y, rfl⟩ := (af.2.1 Φ).2 ⟨hl', LocalHarmonicAnalysis.stab M.π z ⊓ U1 q ⊓ J1.comap (pG q w) ⊓ (χ.ker.map V.subtype).comap (pG q w₀),
    (((oW.inter (U1_open q SA)).inter (oJ.preimage sw.cp))).inter (oχ.preimage sp.cp), fun u hu g => by
      obtain ⟨a, ha, e'⟩ := hu.2
      have : c (pG q w₀ u) = 0 := by
        rw [← e']; exact (hc a).trans (by rw [show χ a = 1 from ha]; simp)
      obtain ⟨a1, a2⟩ := de _ hu.1.2
      rw [hr u (mU u (J1J hu.1.2) (by rw [a1, one_smul]; exact hu.1.1.1) hu.1.1.2 (e' ▸ a.2)), this, a1, a2]
      simp⟩
  refine character_constituent_decomposition q Sc os hl lr af hM hw₀ hw U _ V (fun a => ψ (c a)) J _ (fun g hg => ?_) (fun a ha => ?_) (fun a ha => ?_)
    (fun ρ a v v0 b => sc (ψ.compAddMonoidHom red.toAddMonoidHom).toMonoidHom.toHomUnits (fun e => h1 ?_) ρ a
      ⟨v, v0, fun u => ?_⟩) y hr
  · have a := US1 w wS hw g hg
    have b := US1 w₀ wS₀ hw₀ g hg
    exact ⟨mU g (a ▸ one_mem _) (by rw [a, d1, one_smul, z2 g hg]) (hg.elim (·.1) (sph_U1 q)) (b ▸ one_mem _),
      by simp [a, b, c1, d1, e1]⟩
  · have x := pG_jG_eq_one_of_ne q hw₀ n1 n2 a
    have y := hm _ (le_max_right 1 m) a (VK ha)
    exact ⟨mU _ (x ▸ one_mem _) (by rw [x, d1, one_smul]; exact y.1) y.2 (by rwa [sp.pj]), by simp [x, sp.pj, d1, e1]⟩
  · have x := pG_jG_eq_one_of_ne q hw n1.symm (fun e => n2 (by rw [e, conjPlace_conjPlace_eq_self])) a
    exact ⟨mU _ (by rwa [sw.pj]) (by rw [sw.pj, z1 a ha]) (jG_mem_U1 q hw (JK ha)) (x ▸ one_mem _), by simp [x, sw.pj, c1]⟩
  · ext t
    obtain ⟨t, rfl⟩ := ZMod.ringHom_surjective red t
    simpa using congrArg Units.val (DFunLike.congr_fun e (Multiplicative.ofAdd t))
  · rw [b u u.2, hc]; rfl
end ModularityOverCMFields.RootOfUnityCongruence₂
end
end
