import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.Sheet
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.LatticeFrames
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.ProjectiveQuotient
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Charts

noncomputable section
namespace ArthurParameters.Ambient.Setup.Base

open RamanujanBound Legs
open RamanujanBound.Tube (Test Locally)
open TopologicalSpace RamanujanBound.Witt Matrix
variable {𝔖 : Setup} {𝔅 : 𝔖.Base} {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] {U : Opens 𝔅.Z}

theorem Param.exists_root [IsReduced S] {z} (C : 𝔅.Param z) (e : ℕ) (s : S →ₐ[𝔖.k] 𝔖.k) : ∃ (T : Test 𝔖.k) (a : S →ₐ[𝔖.k] T),
    IsReduced T ∧ (∀ f, ∃ t, t ^ 𝔖.F.p ^ e = a f) ∧ (𝔅.Param fun t => z (t.comp a)) ∧ ∃ t : T →ₐ[𝔖.k] 𝔖.k, t.comp a = s := by
  obtain ⟨T, a, red, r, r', l⟩ : ∃ (T : Test 𝔖.k) (a : S →ₐ[𝔖.k] T), IsReduced T ∧ (∀ f, ∃ t, t ^ 𝔖.F.p ^ e = a f) ∧
      (∀ t, ∃ f, t ^ 𝔖.F.p ^ e = a f) ∧ ∀ s, ∃ t : T →ₐ[𝔖.k] 𝔖.k, t.comp a = s := by
    let φ := iterateFrobeniusEquiv 𝔖.k 𝔖.F.p e
    let i := (algebraMap 𝔖.k S).comp φ.toRingHom
    refine ⟨@Test.of _ _ S _ i.toAlgebra ((RingHom.finiteType_algebraMap.2 ‹_›).comp (.of_surjective _ φ.surjective)),
      @AlgHom.mk _ S S _ _ _ _ i.toAlgebra (frob (𝔖.ι₀ S) e) fun _ => (map_pow ..).symm, ‹_›, fun f => ⟨f, rfl⟩, fun f => ⟨f, rfl⟩, fun s =>
        ⟨@AlgHom.mk _ S _ _ _ _ i.toAlgebra _ (φ.symm.toRingHom.comp s.toRingHom) fun c => φ.symm_apply_eq.2 (s.commutes _), ?_⟩⟩
    exact AlgHom.ext fun f => φ.symm_apply_eq.2 (map_pow s ..)
  choose f h using r'
  refine ⟨T, a, red, r, ⟨fun s t k => AlgHom.ext fun g => iterateFrobenius_inj _ 𝔖.F.p e ?_, fun g => ?_, fun g m k => Affine.of_pow _ (e := e) ?_⟩, l s⟩
  · simpa [← h, iterateFrobenius_def] using congr($(C.injective k) (f g))
  · convert C.isOpen (f g) using 3; rw [Function.Surjective.exists l]; simp [← h]
  · simpa [← h, Pi.pow_def] using C.regular (f g) m k

theorem isOpen_form (f : 𝔅.L.X.A) : IsOpen {z : 𝔅.Z | f ∉ z.1.ideal} :=
  ((PrimeSpectrum.basicOpen f).2.preimage (continuous_induced_dom (f := Variety.Point.toSpec))).preimage continuous_subtype_val

theorem notMem_chart (C : 𝔅.L.Chart) {z : 𝔅.Z} : C.f ∉ z.1.ideal ↔ ∃ s, 𝔅.pt (C.pair s) = z := by
  obtain ⟨x, rfl⟩ := 𝔅.exists_display z
  simp only [pt_eq]; exact (𝔅.L.mem_pt x.mark C.mem).not.trans (C.range x.mark)

theorem param_chart (C : 𝔅.L.Chart) : 𝔅.Param fun s => 𝔅.pt (C.pair s) := by
  refine ⟨fun _ _ e => C.injective congr(($e).1), fun r => ?_, fun {P A m ξ} r fam k => ?_⟩ <;> obtain ⟨e, j, f, d, h⟩ := C.exists_form r
  · have (s : C.R →ₐ[𝔖.k] 𝔖.k) : f ∉ (𝔅.pt (C.pair s)).1.ideal ↔ s r ≠ 0 :=
      (𝔅.L.mem_pt (C.pair s).mark d).not.trans (by simp [h s _ (Pair.mark_pair _), (C.range (C.pair s).mark).2 ⟨s, 1, by simp⟩])
    convert (isOpen_form C.f).inter (isOpen_form f) using 1
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred, notMem_chart]; grind
  · refine A.of_pow (e := e) (A.congr (mul_mem ((𝔅.L.isForm d).regular fam (by simp)) (pow_mem (Affine.inv_mem
      ((𝔅.L.isForm C.mem).regular fam (by simp)) fun s i => (C.range _).2 ⟨_, 𝔅.pt_eq.1 (k s i)⟩) j)) fun s i => ?_)
    obtain ⟨γ, g, l⟩ := 𝔅.pt_eq.1 (k s i).symm
    have := h _ (γ • m s) l
    simp only [𝔅.L.val_smul _ γ g] at this
    simp [this, (C.range _).2 ⟨_, 𝔅.pt_eq.1 (k s i)⟩]

theorem exists_sheet {z} (m : z ∈ U) : ∃ V ≤ U, z ∈ V ∧ Nonempty (𝔅.Sheet V) := by
  obtain ⟨f, n, sub⟩ := exists_form m
  obtain ⟨y, rfl⟩ := 𝔅.exists_display z
  obtain ⟨C, dvd, -, s, e⟩ := 𝔅.L.exists_chart _ f n
  have l : Spans C.N (C.lower.map Witt.mk) fun s => (C.pair s).lower := fun s => (C.lower_eq s).imp fun _ h => ⟨h.1, Matrix.ext h.2⟩
  have u : Spans C.N (C.upper.map Witt.mk) fun s => (C.pair s).upper := fun s => (C.upper_eq s).imp fun _ h => ⟨h.1, Matrix.ext h.2⟩
  generalize C.lower.map (Witt.mk (ι := 𝔖.ι₀ C.R)) = G at l
  generalize C.upper.map (Witt.mk (ι := 𝔖.ι₀ C.R)) = H at u
  obtain ⟨S, a, _, r, P, s, rfl⟩ := (param_chart C).exists_root (C.N * 𝔖.N) s
  obtain ⟨A, B, nA, nB, i⟩ := exists_adapted a l u (fun s => ⟨(C.pair s).isPair.left, by simp⟩) r s
  obtain ⟨A', Y, nA', nY, j⟩ := exists_adapted a l.frob u (fun s => ⟨(C.pair s).isPair.right, by simp⟩) r s
  obtain ⟨T, b, -, r, P, s, rfl⟩ := P.exists_root 𝔖.F.f s
  let g := b (res A.det * res B.det * res A'.det * res Y.det)
  obtain ⟨s, rfl⟩ := exists_away_point (f := g) (s := s) (by simpa [g] using And.intro (And.intro (And.intro nA nB) nA') nY)
  let k := IsScalarTower.toAlgHom 𝔖.k T (Localization.Away g)
  have un (M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) : IsUnit (k (b (res M.det))) ↔ IsUnit (M.map (𝔖.map₀ (k.comp b))) := by
    rw [isUnit_iff_isUnit_det, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, isUnit_iff]; rfl
  have : IsUnit (k g) := IsLocalization.Away.algebraMap_isUnit g
  simp only [g, map_mul k, map_mul b, IsUnit.mul_iff, un] at this
  have root {M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)} (u : IsUnit (M.map (𝔖.map₀ (k.comp b)))) : ∃ N, IsUnit N ∧ Matrix.map N σ = M.map (𝔖.map₀ (k.comp b)) := by
    choose t e using r
    have : (M.map fun w => ⟨fun i => k (t (w.coeff i))⟩).map σ = M.map (𝔖.map₀ (k.comp b)) := by ext; simp [← e, 𝔖.F.q_eq]
    refine ⟨_, ?_, this⟩
    rw [← this, isUnit_iff_isUnit_det, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, isUnit_iff, res_σ, isUnit_pow_iff 𝔖.F.one_lt_q.ne_bot] at u
    rwa [isUnit_iff_isUnit_det, isUnit_iff]
  obtain ⟨A₁, uA, eA⟩ := root this.1.1.1
  obtain ⟨A₂, uA', eA'⟩ := root this.1.2
  obtain ⟨Y₁, uY, eY⟩ := root this.2
  obtain ⟨x, p⟩ := Setup.exists_display ((l.map a).map (k.comp b)) ((u.map a).map (k.comp b)) uA uA' this.1.1.2 uY
    (by simpa only [eA, Matrix.map_mul, map_wt] using congr(($i).map (𝔖.map₀ (k.comp b))))
    (by simpa only [eA', eY, Matrix.map_mul, map_wt, map_map_σ] using congr(($j).map (𝔖.map₀ (k.comp b))))
  replace P : 𝔅.Param fun s => 𝔅.pt (x.map s).pair := by simpa only [p, AlgHom.comp_assoc] using P.away g
  refine ⟨⟨_, P.isOpen 1⟩, fun w ⟨t, _, h⟩ => sub w fun m => ?_, ⟨s, by simp, by rw [p, ← e]; rfl⟩, ⟨⟨.of (Localization.Away g), x, P, by simp⟩⟩⟩
  exact (notMem_chart C).2 ⟨_, p t ▸ h⟩ (Ideal.mem_of_dvd _ dvd m)

end ArthurParameters.Ambient.Setup.Base
