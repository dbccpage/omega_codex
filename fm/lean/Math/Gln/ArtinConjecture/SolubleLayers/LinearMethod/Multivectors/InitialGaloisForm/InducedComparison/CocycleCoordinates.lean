import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.InducedComparison.EvenTransport
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.InducedComparison.BoundaryBasisCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Induction
open Filter
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
open Blk (Weil gal)
open Fam (RotationKernelField rotationKernelField_le)
open Fam.GalAux
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

def Lies (b : D.B.PrimesAboveP D.K × ZMod p) (w : D.B.PrimesAboveP (RotationKernelField D)) : Prop :=
  ∃ (s : Weil p) (l : D.K.toSubgroup), l • (0 : ZMod p) = b.2 ∧ w.emb = D.B.dec₀ (gal s)⁻¹ * b.1.emb * l

theorem dec_mem {g s} (h : D.B.dec g s ∈ D.K) : D.B.dec g s ∈ D.K1 := D.K1_split _ (D.B.place_mem g) ⟨D.B.mem_D.2 ⟨s, rfl⟩, D.K_le_F h⟩

theorem exists_vertices : ∃ W : D.B.PrimesAboveP D.K × ZMod p ≃ D.B.PrimesAboveP (RotationKernelField D), ∀ b, Lies D b (W b) := by
  have (w : D.B.PrimesAboveP (RotationKernelField D)) : ∃ b, Lies D b w := by
    obtain ⟨s, l, m, e⟩ := exists_link D.K 1 w
    generalize D.B.pr _ _ = v at e
    exact ⟨(v, _), s⁻¹, ⟨l, m⟩, rfl, by simpa using e⟩
  choose f hf using this
  suffices h : f.Bijective from ⟨(Equiv.ofBijective f h).symm, h.2.forall.2 fun w => by simpa using hf w⟩
  refine ⟨fun w w' k => ?_, fun ⟨v, j⟩ => ?_⟩
  · obtain ⟨s, l, a, e⟩ := hf w
    obtain ⟨s', l', a', e'⟩ := hf w'
    rw [← k] at a' e'
    rw [← w.prime_of_embedding_eq, ← w'.prime_of_embedding_eq, D.B.pr_eq_iff_exists_mul]
    exact ⟨(gal s')⁻¹ * gal s, _, ((sites D).mem (l⁻¹ * l')).1 ((mul_smul ..).trans (inv_smul_eq_iff.2 (a'.trans a.symm))), by simp [e, e', mul_assoc]⟩
  obtain ⟨l, a : l • j = 0⟩ := (sites D).trans j
  obtain ⟨t, x, m, e⟩ := D.B.pr_eq_iff_exists_mul.1 (D.B.pr (RotationKernelField D) (v.emb * l.1⁻¹)).prime_of_embedding_eq.symm
  generalize D.B.pr _ _ = w at e
  obtain ⟨s, l', a', e'⟩ := hf w
  have k := eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq (e'.symm.trans e))
  let y := l⁻¹ * (sites D).inc ⟨x, m⟩ * l'⁻¹
  replace k : (f w).1.emb = D.B.dec₀ (gal s * t) * v.emb * y := k.trans (by simp [y, mul_assoc])
  have q : (f w).1 = v := by rw [← v.prime_of_embedding_eq, D.B.pr_eq_iff_exists_mul.2 ⟨_, _, y.2, k⟩, Base.PrimesAboveP.prime_of_embedding_eq]
  have d : D.B.dec v.emb (gal s * t) = (y⁻¹).1 := by
    rw [Base.dec_apply, mul_assoc, ← mul_inv_eq_of_eq_mul k, q]; simp
  have z : y⁻¹ • j = j := D.act_K1 (d ▸ dec_mem D (d ▸ (y⁻¹).2)) _
  have fix : ((sites D).inc ⟨x, m⟩)⁻¹ • (0 : ZMod p) = 0 := (sites D).fix ⟨x, m⟩⁻¹
  exact ⟨w, Prod.ext q (by simpa only [y, mul_inv_rev, inv_inv, mul_smul, a, fix, a'] using z)⟩

variable {D} {b : D.B.PrimesAboveP D.K × ZMod p} {w : D.B.PrimesAboveP (RotationKernelField D)}

theorem Lies.transport (h : Lies D b w) : ∃ (s : Weil p) (l : D.K.toSubgroup) (k : Onto w.K b.1.K s), Even (Blk.deg s) ∧ l • (0 : ZMod p) = b.2 ∧
    ∀ t, D.B.loc D.K b.1.emb t * l = l * (sites D).inc (D.B.loc (RotationKernelField D) w.emb (k.hom t)) := by
  obtain ⟨s, l, a, e⟩ := h
  have k (t) : D.B.dec w.emb ((gal s)⁻¹ * t * gal s) = l.1⁻¹ * (D.B.dec b.1.emb t * l) := by simp [Base.dec_apply, e, mul_assoc]
  refine ⟨s, l, fun t => ?_, ?_, a, fun t => Subtype.ext (mul_eq_of_eq_inv_mul (k t)).symm⟩
  · rw [D.B.fixingSubgroup_fld, D.B.fixingSubgroup_fld]
    refine (and_iff_left_of_imp fun h => (D.mem_K1.1 (dec_mem D h)).2).trans ?_
    rw [k]; exact (mul_mem_cancel_left l⁻¹.2).trans (mul_mem_cancel_right l.2)
  · have m := w.emb_mem
    rwa [e, mul_mem_cancel_right (H := D.B.E₀) (Base.Over.le_E₀ l.2), mul_mem_cancel_right b.1.emb_mem, map_inv, inv_mem_iff, ← D.B.dec_one,
      D.B.dec_mem_E₀, Blk.WeilDegreesDigits.even_iff] at m

variable {C G G₁ Λ : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G₁] [TopologicalSpace G₁] [IsFiniteZpModule p G₁]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Fam.IsIso D.B]
  {π : D.K.toSubgroup →ₜ* G} {π₁ : (RotationKernelField D).toSubgroup →ₜ* G₁} [D.B.HasEll π] [D.B.HasEll π₁]

theorem twist_eq {K : PField p} [FiniteDimensional ℚ_[p] K] {ψ r : K.fixingSubgroup →ₜ* Cˣ} {q : K.fixingSubgroup →ₜ* G} {χ : Chars G C}
    (h : ∀ t, r t = ψ t * χ (q t)) : Blk.twist (onUnits ψ) (onUnits q) χ = onUnits r := ContinuousMonoidHom.ext fun u => (h (art K u)).symm

attribute [local irreducible] art in
theorem Lies.rows (h : Lies D b w) {φ : G₁ →ₜ* G} (hφ : ∀ g, φ (π₁ g) = π ((sites D).inc g)) {χ₀ : Chars G₁ C}
    (up : Tendsto (fun χ : Chars G C => χ₀ * χ.comp φ) ((D.B.edge π).near C) ((D.B.edge π₁).near C))
    {ρ : MatRep D.K.toSubgroup (ZMod p) C} (zero : ∀ (g : D.K.toSubgroup) i j, g • j ≠ i → ρ g i j = 0) (corner : ∀ g, ρ ((sites D).inc g) 0 0 = χ₀ (π₁ g))
    {ψ : b.1.K.fixingSubgroup →ₜ* Cˣ} (hψ : ∀ s, ρ (D.B.loc D.K b.1.emb s) b.2 b.2 = ψ s)
    {F : Blk.Frame w.K} {B : Blk.Bd F} {F' : Blk.Frame b.1.K} (B' : Blk.Bd F') {j : Blk.Unr p →+* Λ}
    (H : CharacterCase.Halves B (D.B.edge π₁) (π₁.comp (D.B.loc (RotationKernelField D) w.emb)) j) {ι : Λ →+* C} (pt : IsPoint ι) (hj : ∀ a, ι (j a) = algebraMap (PadicAlgCl p) C a) :
    letI δ (χ : Chars G C) := Blk.twist (onUnits ψ) (D.B.comp b.1.emb π) χ
    ∃ (ε : ∀ t, Fin (half b.1.K) ≃ cmType w.K t) (d : Chars G C → C), Chars.HolOn {χ | Blk.Off (δ χ)} d ∧ (∀ χ, Blk.Off (δ χ) → d χ ≠ 0) ∧
      ∀ᶠ χ in (D.B.edge π).near C, ∃ Q : Emb p b.1.K → Fin (half b.1.K) → C, d χ * ∏ t, (Matrix.of fun i => Q (enum _ t i)).det = 1 ∧
        ∀ y ∈ Blk.cocycles fun g => (χ (π g) : C) • ρ g, CharacterCase.cl (δ χ) (fun s => y (D.B.loc D.K b.1.emb s) b.2) =
          ∑ σ, (∑ i, Q σ i * ArtinSoluble.C.Gal.val (chainAt ι (H.c (ε (side σ) i).1) (χ₀ * χ.comp φ))
            fun g => y ((sites D).inc (D.B.loc (RotationKernelField D) w.emb g)) 0) • B'.h (δ χ) σ := by
  obtain ⟨s, l, k, even, a, e⟩ := h.transport
  have ind : Rep.Ind.IsInd (sites D).C ρ (.ofChar (χ₀.comp π₁).toMonoidHom) := ⟨zero, fun g => (corner g).trans (by simp)⟩
  have fix (t) : D.B.loc D.K b.1.emb t • b.2 = b.2 := D.act_K1 (dec_mem D (D.B.loc D.K b.1.emb t).2) _
  have ne : ρ l b.2 0 ≠ 0 := left_ne_zero_of_mul_eq_one ((ind.mul a l⁻¹ b.2).symm.trans (by simp))
  have e₁ (t) : χ₀ (π₁ (D.B.loc (RotationKernelField D) w.emb (k.hom t))) = ψ t := Units.ext <| mul_right_cancel₀ ne <| by
    rw [← hψ, ← ind.mul (fix t), e, mul_comm]; exact .trans (by simp; rfl) (ind.mul_inc ..).symm
  have e₂ (t) : φ (π₁ (D.B.loc (RotationKernelField D) w.emb (k.hom t))) = π (D.B.loc D.K b.1.emb t) := by
    rw [hφ, eq_mul_inv_of_mul_eq (e t), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  let q := π₁.comp (D.B.loc (RotationKernelField D) w.emb)
  have e₃ (χ : Chars G C) (t) : (χ₀ * χ.comp φ).comp q (k.hom t) = ψ t * χ (π (D.B.loc D.K b.1.emb t)) := by rw [← e₁, ← e₂]; rfl
  have d₁ (χ : Chars G C) : Blk.twist (onUnits (χ₀.comp q)) (onUnits (φ.comp q)) χ = onUnits ((χ₀ * χ.comp φ).comp q) := twist_eq fun _ => rfl
  have d₂ (χ : Chars G C) : Blk.twist (onUnits ψ) (D.B.comp b.1.emb π) χ = onUnits (((χ₀ * χ.comp φ).comp q).comp k.hom) :=
    twist_eq (q := π.comp (D.B.loc D.K b.1.emb)) (e₃ χ)
  have cj (χ : Chars G C) := Onto.conj (C := C) k (r := (χ₀ * χ.comp φ).comp q) (d₁ χ) (d₂ χ)
  have ha : Chars.Hol fun χ : Chars G C => (χ (π l) : C) * ρ l b.2 0 := Chars.Hol.mul (Chars.Hol.apply (C := C) (π l)) (Chars.Hol.const (ρ l b.2 0))
  obtain ⟨ε, d, n, hol, hd⟩ := Onto.exists_matrix (C := C) (G := G) D.p_ne_two B B' k even cj ha fun χ => mul_ne_zero (χ (π l)).ne_zero ne
  refine ⟨ε, d, hol, fun χ o => (hd χ o).1, ?_⟩
  filter_upwards [near_twist (Fam.RankOneConditions.isLocal D.B π b.1.emb) (onUnits ψ) 0, up.eventually (coords pt H hj),
    up.eventually ((Fam.RankOneConditions.isLocal D.B π₁ w.emb).near (R := C) 1 (max n B.c))] with χ o co near
  replace near := near (Blk.twist (onUnits (χ₀.comp q)) (onUnits (φ.comp q)) χ) fun _ _ => (mul_one _).symm
  obtain ⟨Q, det, hQ⟩ := (hd χ o.2).2 (near.mono (le_max_left ..))
  refine ⟨Q, det, fun y hy => ?_⟩
  have mul {g : D.K.toSubgroup} {i j : ZMod p} (a : g • j = i) (x) : y (g * x) i = y g i + χ (π g) * ρ g i j * y x j := by
    rw [hy.2, Matrix.smul_mulVec, mul_assoc]; exact congrArg (_ + _ * ·) (ind.mvec a (y x))
  have c : CharacterCase.DL.Coc ((χ₀ * χ.comp φ).comp q) fun g => y ((sites D).inc (D.B.loc (RotationKernelField D) w.emb g)) 0 :=
    ⟨(continuous_apply _).comp (hy.1.comp ((continuous_inclusion (sites D).le).comp (D.B.loc _ _).continuous)), fun g x => by
      simp only [map_mul]
      rw [mul (i := 0) (j := 0) ((sites D).fix _), corner, ← hφ, mul_comm (χ _ : C)]; rfl⟩
  rw [← hQ fun σ => ArtinSoluble.C.Gal.val (chainAt ι (H.c σ) (χ₀ * χ.comp φ)) fun g => y ((sites D).inc (D.B.loc (RotationKernelField D) w.emb g)) 0,
    ← co _ (d₁ χ) (near.mono (le_max_right ..)) _ c,
    ← Onto.cl_eq (C := C) k (r := (χ₀ * χ.comp φ).comp q) (d₁ χ) (d₂ χ) c _ (-y l b.2)]
  refine congrArg (CharacterCase.cl _) (funext fun t => ?_)
  have := mul (fix t) l
  rw [e, mul a, hψ] at this
  rw [e₃, Units.val_mul]; linear_combination -this

end ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
