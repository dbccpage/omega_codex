import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.RegularCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.WeilGroupMonotonicity
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
section
open scoped Classical Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.DeepCharacterCliffordTheory
open WeilDeligneTheory
variable {Γ : Type} [Group Γ]
def CosetSum₂ {M : Type} [AddCommMonoid M] (U U' : Subgroup Γ) (f : Γ → M) : M := ∑ᶠ x : U ⧸ U'.subgroupOf U, f (x.out : Γ)
section av
variable {M : Type} [AddCommMonoid M] {U U' V V' : Subgroup Γ}
theorem q_eq {a b : U} (h : (QuotientGroup.mk a : U ⧸ U'.subgroupOf U) = QuotientGroup.mk b) : (a : Γ)⁻¹ * b ∈ U' :=
  Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
theorem cosetSum_map (φ : Γ → Γ) (f : Γ → M) (h1 : ∀ a ∈ U, φ a ∈ V) (h2 : ∀ a ∈ U, ∀ b ∈ U, a⁻¹ * b ∈ U' ↔ (φ a)⁻¹ * φ b ∈ V')
    (h3 : ∀ c ∈ V, ∃ a ∈ U, (φ a)⁻¹ * c ∈ V') (hf : ∀ c ∈ V, ∀ c' ∈ V, c⁻¹ * c' ∈ V' → f c = f c') :
    CosetSum₂ U U' (fun u => f (φ u)) = CosetSum₂ V V' f := by
  let e : U ⧸ U'.subgroupOf U → V ⧸ V'.subgroupOf V := fun x => QuotientGroup.mk ⟨φ x.out, h1 _ x.out.2⟩
  refine finsum_eq_of_bijective e ⟨fun x y h => ?_, fun z => ?_⟩ fun x => ?_
  · rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 ((h2 _ x.out.2 _ y.out.2).2 (q_eq h))
  · obtain ⟨a, ha, h⟩ := h3 _ z.out.2
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
    have k := (h2 _ (QuotientGroup.mk ⟨a, ha⟩ : U ⧸ U'.subgroupOf U).out.2 _ ha).1
      (q_eq (QuotientGroup.out_eq' (QuotientGroup.mk ⟨a, ha⟩ : U ⧸ U'.subgroupOf U)))
    rw [← z.out_eq]
    refine QuotientGroup.eq.2 ?_
    have := V'.mul_mem k h
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using this
  · exact hf _ (h1 _ x.out.2) _ (e x).out.2 (q_eq (a := ⟨φ x.out, h1 _ x.out.2⟩) (QuotientGroup.out_eq' (e x)).symm)
theorem cosetSum_congr {f f' : Γ → M} (h : ∀ u ∈ U, f u = f' u) : CosetSum₂ U U' f = CosetSum₂ U U' f' := finsum_congr fun x => h _ x.out.2
theorem inv_of {f : Γ → M} (hf : ∀ u ∈ V, ∀ v ∈ V', f (u * v) = f u) : ∀ c ∈ V, ∀ c' ∈ V, c⁻¹ * c' ∈ V' → f c = f c' :=
  fun c hc c' _ h => by simpa using (hf c hc _ h).symm
theorem cosetSum_mul_left_invariant {f : Γ → M} (hf : ∀ u ∈ U, ∀ v ∈ U', f (u * v) = f u) {w : Γ} (hw : w ∈ U) :
    CosetSum₂ U U' (fun u => f (w * u)) = CosetSum₂ U U' f :=
  cosetSum_map (w * ·) f (fun a h => U.mul_mem hw h) (fun a _ b _ => by simp [mul_assoc])
    (fun c h => ⟨w⁻¹ * c, U.mul_mem (U.inv_mem hw) h, by simp⟩) (inv_of hf)
theorem cosetSum_conj {f : Γ → M} (hf : ∀ u ∈ V, ∀ v ∈ V', f (u * v) = f u) (s : Γ) (h : ∀ a, a ∈ U ↔ s * a * s⁻¹ ∈ V)
    (h' : ∀ a, a ∈ U' ↔ s * a * s⁻¹ ∈ V') : CosetSum₂ U U' (fun u => f (s * u * s⁻¹)) = CosetSum₂ V V' f :=
  cosetSum_map (fun a => s * a * s⁻¹) f (fun a ha => (h a).1 ha) (fun a _ b _ => by rw [h']; simp [mul_assoc])
    (fun c hc => ⟨s⁻¹ * c * s, (h _).2 (by simpa [mul_assoc] using hc), by simp [mul_assoc]⟩) (inv_of hf)
theorem map_cosetSum₂ {M' : Type} [AddCommMonoid M'] [(U'.subgroupOf U).FiniteIndex] (L : M →+ M') (f : Γ → M) :
    L (CosetSum₂ U U' f) = CosetSum₂ U U' (fun u => L (f u)) := L.map_finsum (Set.toFinite _)
theorem cosetSum_finset_sum {ι : Type} [Fintype ι] [(U'.subgroupOf U).FiniteIndex] (f : ι → Γ → M) :
    CosetSum₂ U U' (fun u => ∑ i, f i u) = ∑ i, CosetSum₂ U U' (f i) := by
  have := Fintype.ofFinite (U ⧸ U'.subgroupOf U)
  simp only [CosetSum₂, finsum_eq_sum_of_fintype]; exact Finset.sum_comm
theorem cosetSum_const₂ [(U'.subgroupOf U).FiniteIndex] (a : M) : CosetSum₂ U U' (fun _ => a) = U'.relIndex U • a := by
  have := Fintype.ofFinite (U ⧸ U'.subgroupOf U)
  simp [CosetSum₂, finsum_eq_sum_of_fintype, Subgroup.relIndex, Subgroup.index]
theorem idx_ne [h : (U'.subgroupOf U).FiniteIndex] : (U'.relIndex U : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.index_ne_zero
end av
def IsMultiplicativeOn₂ (U : Subgroup Γ) (μ : Γ → ℂ) : Prop := μ 1 = 1 ∧ ∀ a ∈ U, ∀ b ∈ U, μ (a * b) = μ a * μ b
variable {U U' W : Subgroup Γ}
def IsMultiplicativeOn₂.hom {μ : Γ → ℂ} (h : IsMultiplicativeOn₂ U μ) : U →* ℂ := ⟨⟨fun u => μ u, h.1⟩, fun a b => h.2 _ a.2 _ b.2⟩
theorem IsMultiplicativeOn₂.mul {μ ν : Γ → ℂ} (h : IsMultiplicativeOn₂ U μ) (k : IsMultiplicativeOn₂ U ν) : IsMultiplicativeOn₂ U fun u => μ u * ν u :=
  ⟨by simp [h.1, k.1], fun a ha b hb => by simp only [h.2 a ha b hb, k.2 a ha b hb]; ring⟩
theorem IsMultiplicativeOn₂.inv {μ : Γ → ℂ} (h : IsMultiplicativeOn₂ U μ) : IsMultiplicativeOn₂ U fun u => (μ u)⁻¹ :=
  ⟨by simp [h.1], fun a ha b hb => by simp only [h.2 a ha b hb]; ring⟩
theorem IsMultiplicativeOn₂.ne {μ : Γ → ℂ} (h : IsMultiplicativeOn₂ U μ) {u : Γ} (hu : u ∈ U) : μ u ≠ 0 := fun e => by
  have := h.2 u hu _ (U.inv_mem hu); simp [e, h.1] at this
theorem IsMultiplicativeOn₂.cls {l : Γ → ℂ} (k : IsMultiplicativeOn₂ U l) {s u : Γ} (hs : s ∈ U) (hu : u ∈ U) : l (s * u * s⁻¹) = l u := by
  rw [k.2 _ (U.mul_mem hs hu) _ (U.inv_mem hs), k.2 _ hs _ hu, mul_comm (l s), mul_assoc, ← k.2 _ hs _ (U.inv_mem hs)]
  simp [k.1]
theorem cosetSum_const_mul₂ [(U'.subgroupOf U).FiniteIndex] (a : ℂ) (f : Γ → ℂ) : CosetSum₂ U U' (fun u => a * f u) = a * CosetSum₂ U U' f :=
  (map_cosetSum₂ (AddMonoidHom.mulLeft a) f).symm
theorem coef {ι : Type} [Fintype ι] (d : ι → ℂ) (μ : ι → Γ → ℂ) (hμ : ∀ i, IsMultiplicativeOn₂ U (μ i)) (S : ℂ)
    (h : ∀ u ∈ U, ∑ i, d i * μ i u = S) : S = ∑ i, if ∀ u ∈ U, μ i u = 1 then d i else 0 := by
  have li := linearIndependent_monoidHom U ℂ
  have e : (∑ i, Finsupp.single (hμ i).hom (d i)) = Finsupp.single (1 : U →* ℂ) S := by
    apply li
    funext u
    simpa [map_sum, IsMultiplicativeOn₂.hom] using h u u.2
  have := DFunLike.congr_fun e 1
  rw [Finsupp.single_eq_same, Finsupp.finsetSum_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.single_apply]
  exact if_congr ⟨fun h u hu => DFunLike.congr_fun h ⟨u, hu⟩, fun h => MonoidHom.ext fun u => h u u.2⟩ rfl rfl
theorem cosetSum_character_combination [(U'.subgroupOf U).FiniteIndex] {ι : Type} [Fintype ι] (d : ι → ℂ) (μ : ι → Γ → ℂ) (hμ : ∀ i, IsMultiplicativeOn₂ U (μ i)) (f : Γ → ℂ)
    (h : ∀ u ∈ U, f u = ∑ i, d i * μ i u) (hf : ∀ u ∈ U, ∀ v ∈ U', f (u * v) = f u) :
    CosetSum₂ U U' f = U'.relIndex U * ∑ i, if ∀ u ∈ U, μ i u = 1 then d i else 0 := by
  rw [coef (fun i => d i * CosetSum₂ U U' (μ i)) μ hμ (CosetSum₂ U U' f) fun w hw => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with k
    · rw [cosetSum_congr k, cosetSum_const₂]; simp [mul_comm]
    · simp
  · rw [← cosetSum_mul_left_invariant hf hw, cosetSum_congr (f' := fun u => ∑ i, d i * μ i w * μ i u), cosetSum_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_right_comm]
      exact map_cosetSum₂ (AddMonoidHom.mulLeft (d i * μ i w)) _
    · intro u hu
      rw [h _ (U.mul_mem hw hu)]
      exact Finset.sum_congr rfl fun i _ => by rw [(hμ i).2 w hw u hu, mul_assoc]
variable {n : ℕ}
theorem idem_fac (e : Mat n ℂ) (h : e * e = e) : ∃ (d : ℕ) (B : Matrix (Fin n) (Fin d) ℂ) (C : Matrix (Fin d) (Fin n) ℂ),
    B * C = e ∧ C * B = 1 := by
  let R := LinearMap.range (Matrix.toLin' e)
  let b := Module.finBasis ℂ R
  let p := Pi.basisFun ℂ (Fin n)
  refine ⟨_, LinearMap.toMatrix b p R.subtype, LinearMap.toMatrix p b (Matrix.toLin' e).rangeRestrict, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, show R.subtype ∘ₗ (Matrix.toLin' e).rangeRestrict = Matrix.toLin' e from rfl]
    simp [p]
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    ext1 ⟨_, v, rfl⟩
    ext1
    simp [h]
theorem idem_zero (e : Mat n ℂ) (h : e * e = e) (t : e.trace = 0) : e = 0 := by
  obtain ⟨d, B, C, rfl, k⟩ := idem_fac e h
  rw [Matrix.trace_mul_comm, k] at t
  obtain rfl : d = 0 := by simpa using t
  ext i j; simp [Matrix.mul_apply]
structure IsRepTrivialOn (W U' : Subgroup Γ) (r : Γ → Mat n ℂ) : Prop where
  one : r 1 = 1
  mul : ∀ a ∈ W, ∀ b ∈ W, r (a * b) = r a * r b
  lev : ∀ v ∈ U', r v = 1
  le : U' ≤ W
def pj (U U' : Subgroup Γ) (r : Γ → Mat n ℂ) : Mat n ℂ := (U'.relIndex U : ℂ)⁻¹ • CosetSum₂ U U' r
section pj
variable [(U'.subgroupOf U).FiniteIndex] {r : Γ → Mat n ℂ}
theorem IsRepTrivialOn.inv (h : IsRepTrivialOn W U' r) {u : Γ} (hu : u ∈ W) {v : Γ} (hv : v ∈ U') : r (u * v) = r u := by
  rw [h.mul u hu v (h.le hv), h.lev v hv, mul_one]
theorem mul_cosetProjector (A : Mat n ℂ) : A * pj U U' r = pj U U' fun u => A * r u := by
  rw [pj, pj, mul_smul_comm]; congr 1; exact map_cosetSum₂ (AddMonoidHom.mulLeft A) _
theorem cosetProjector_mul (A : Mat n ℂ) : pj U U' r * A = pj U U' fun u => r u * A := by
  rw [pj, pj, smul_mul_assoc]; congr 1; exact map_cosetSum₂ (AddMonoidHom.mulRight A) _
theorem trace_cosetProjector : (pj U U' r).trace = (U'.relIndex U : ℂ)⁻¹ * CosetSum₂ U U' fun u => (r u).trace := by
  rw [pj, Matrix.trace_smul, smul_eq_mul]; congr 1; exact map_cosetSum₂ (Matrix.traceLinearMap (Fin n) ℂ ℂ).toAddMonoidHom _
theorem IsRepTrivialOn.left (h : IsRepTrivialOn U U' r) {w : Γ} (hw : w ∈ U) : r w * pj U U' r = pj U U' r := by
  rw [mul_cosetProjector, pj, pj, ← cosetSum_mul_left_invariant (f := r) (fun u hu v hv => h.inv hu hv) hw]
  congr 1; exact cosetSum_congr fun u hu => (h.mul w hw u hu).symm
theorem IsRepTrivialOn.idem (h : IsRepTrivialOn U U' r) : pj U U' r * pj U U' r = pj U U' r := by
  rw [cosetProjector_mul, pj, cosetSum_congr fun u hu => h.left hu, cosetSum_const₂, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ idx_ne, one_smul]
def NormalisesSubgroupPair (W U U' : Subgroup Γ) : Prop := U ≤ W ∧ ∀ s ∈ W, (∀ a, a ∈ U ↔ s * a * s⁻¹ ∈ U) ∧ ∀ a, a ∈ U' ↔ s * a * s⁻¹ ∈ U'
theorem mul_projector_eq_projector_mul_of_conj {r' : Γ → Mat n ℂ} (N : NormalisesSubgroupPair W U U') (h : IsRepTrivialOn U U' r') {s : Γ} (hs : s ∈ W) (A : Mat n ℂ)
    (e : ∀ u ∈ U, A * r u = r' (s * u * s⁻¹) * A) : A * pj U U' r = pj U U' r' * A := by
  rw [mul_cosetProjector, cosetProjector_mul, pj, pj, ← cosetSum_conj (U := U) (U' := U') (f := fun u => r' u * A) (fun u hu v hv => by rw [h.inv hu hv]) s
    (N.2 s hs).1 (N.2 s hs).2, cosetSum_congr e]
omit [(U'.subgroupOf U).FiniteIndex] in
theorem IsRepTrivialOn.res (h : IsRepTrivialOn W U' r) (le : U ≤ W) (le' : U' ≤ U) : IsRepTrivialOn U U' r := ⟨h.one, fun a ha b hb => h.mul a (le ha) b (le hb), h.lev, le'⟩
theorem inv_rep (N : NormalisesSubgroupPair W U U') (le : U' ≤ U) (h : IsRepTrivialOn W U' r) : ∃ (d : ℕ) (ρ : W →* Mat d ℂ), (∀ u : W, (u : Γ) ∈ U → ρ u = 1) ∧
    ∀ g : W, (ρ g).trace = (U'.relIndex U : ℂ)⁻¹ * CosetSum₂ U U' fun u => (r (g * u)).trace := by
  have h' := h.res N.1 le
  obtain ⟨d, B, C, e, k⟩ := idem_fac _ h'.idem
  have eB : pj U U' r * B = B := by rw [← e, Matrix.mul_assoc, k, Matrix.mul_one]
  have cm : ∀ s ∈ W, r s * pj U U' r = pj U U' r * r s := fun s hs => mul_projector_eq_projector_mul_of_conj N h' hs _ fun u hu => by
    have hu' := N.1 hu
    rw [← h.mul _ hs _ hu', ← h.mul _ (W.mul_mem (W.mul_mem hs hu') (W.inv_mem hs)) _ hs]; simp
  refine ⟨d, ⟨⟨fun g => C * r g * B, by simp [h.one, k]⟩, fun a b => ?_⟩, fun u hu => ?_, fun g => ?_⟩
  · calc C * r (a * b) * B = C * (r a * (r b * pj U U' r)) * B := by
          rw [h.mul _ a.2 _ b.2]; simp only [Matrix.mul_assoc, eB]
      _ = _ := by rw [cm _ b.2, ← e]; simp only [Matrix.mul_assoc]
  · show C * r u * B = 1
    rw [← eB, Matrix.mul_assoc, ← Matrix.mul_assoc (r u), h'.left hu, eB, k]
  · show (C * r g * B).trace = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, e, mul_cosetProjector, trace_cosetProjector]
    congr 1; exact cosetSum_congr fun u hu => by rw [h.mul _ g.2 _ (N.1 hu)]
def IsCharacterTrivialOn (U U' : Subgroup Γ) (l : Γ → ℂ) : Prop := IsMultiplicativeOn₂ U l ∧ ∀ v ∈ U', l v = 1
def ee (U U' : Subgroup Γ) (r : Γ → Mat n ℂ) (l : Γ → ℂ) : Mat n ℂ := pj U U' fun u => (l u)⁻¹ • r u
variable {l l' : Γ → ℂ}
omit [(U'.subgroupOf U).FiniteIndex] in
theorem IsRepTrivialOn.tw (h : IsRepTrivialOn U U' r) (k : IsCharacterTrivialOn U U' l) : IsRepTrivialOn U U' fun u => (l u)⁻¹ • r u :=
  ⟨by simp [k.1.1, h.one], fun a ha b hb => by simp [k.1.2 a ha b hb, h.mul a ha b hb, smul_smul], fun v hv => by
    simp [k.2 v hv, h.lev v hv], h.le⟩
theorem mul_ee_eq_smul_of_mem (h : IsRepTrivialOn U U' r) (k : IsCharacterTrivialOn U U' l) {w : Γ} (hw : w ∈ U) : r w * ee U U' r l = l w • ee U U' r l := by
  conv_rhs => rw [ee, ← (h.tw k).left hw]
  simp [smul_smul, k.1.ne hw, ee]
theorem trace_mul_eigenProjector (h : IsRepTrivialOn W U' r) (le : U ≤ W) {g : Γ} (hg : g ∈ W) :
    (r g * ee U U' r l).trace = (U'.relIndex U : ℂ)⁻¹ * CosetSum₂ U U' fun u => (r (g * u)).trace * (l u)⁻¹ := by
  rw [ee, mul_cosetProjector, trace_cosetProjector]; congr 1
  exact cosetSum_congr fun u hu => by simp [h.mul g hg u (le hu), mul_comm]
theorem eigenProjector_conj (N : NormalisesSubgroupPair W U U') (le : U' ≤ U) (h : IsRepTrivialOn W U' r) (k : IsCharacterTrivialOn U U' l') {s : Γ} (hs : s ∈ W)
    (e : ∀ u ∈ U, l' (s * u * s⁻¹) = l u) : r s * ee U U' r l = ee U U' r l' * r s :=
  mul_projector_eq_projector_mul_of_conj N ((h.res N.1 le).tw k) hs _ fun u hu => by
    have hu' := N.1 hu
    rw [mul_smul_comm, smul_mul_assoc, e u hu, ← h.mul _ hs _ hu', ← h.mul _ (W.mul_mem (W.mul_mem hs hu') (W.inv_mem hs)) _ hs]; simp
theorem ee_mul_ee_eq_zero_of_ne (N : NormalisesSubgroupPair W U U') (le : U' ≤ U) (h : IsRepTrivialOn W U' r) (k : IsCharacterTrivialOn U U' l) (k' : IsCharacterTrivialOn U U' l') (d : ∃ u ∈ U, l u ≠ l' u) :
    ee U U' r l * ee U U' r l' = 0 := by
  obtain ⟨u, hu, d⟩ := d
  have h' := h.res N.1 le
  have e := congrArg (· * ee U U' r l') (eigenProjector_conj N le h k (N.1 hu) fun v hv => k.1.cls hu hv)
  simp only [mul_assoc, mul_ee_eq_smul_of_mem h' k hu, mul_ee_eq_smul_of_mem h' k' hu, smul_mul_assoc, mul_smul_comm] at e
  rw [← sub_eq_zero, ← sub_smul] at e
  exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 d)
theorem tr_off (N : NormalisesSubgroupPair W U U') (le : U' ≤ U) (h : IsRepTrivialOn W U' r) (k : IsCharacterTrivialOn U U' l) (k' : IsCharacterTrivialOn U U' l') (d : ∃ u ∈ U, l u ≠ l' u)
    {s : Γ} (hs : s ∈ W) (e : ∀ u ∈ U, l' (s * u * s⁻¹) = l u) : (r s * ee U U' r l).trace = 0 := by
  have i : ee U U' r l * ee U U' r l = ee U U' r l := ((h.res N.1 le).tw k).idem
  rw [← i, ← mul_assoc, eigenProjector_conj N le h k' hs e, Matrix.trace_mul_comm, ← mul_assoc, ee_mul_ee_eq_zero_of_ne N le h k k' d]; simp
theorem sum_eigenProjector_eq_one (N : NormalisesSubgroupPair W U U') (le : U' ≤ U) (h : IsRepTrivialOn W U' r) {ι : Type} [Fintype ι] (L : ι → Γ → ℂ) (k : ∀ i, IsCharacterTrivialOn U U' (L i))
    (d : ∀ i j, i ≠ j → ∃ u ∈ U, L i u ≠ L j u) (m : ℂ) (e : ∀ u ∈ U, (r u).trace = ∑ i, m * L i u) : ∑ i, ee U U' r (L i) = 1 := by
  have h' := h.res N.1 le
  have t : ∀ i, (ee U U' r (L i)).trace = m := fun i => by
    have := trace_mul_eigenProjector (U := U) (l := L i) h N.1 W.one_mem
    rw [h.one, one_mul] at this
    rw [this, cosetSum_character_combination (fun _ => m) (fun j u => L j u * (L i u)⁻¹) fun j => (k j).1.mul (k i).1.inv, ← mul_assoc, inv_mul_cancel₀ idx_ne,
      one_mul, Finset.sum_eq_single i, if_pos fun u hu => mul_inv_cancel₀ ((k i).1.ne hu)]
    · intro j _ ji
      obtain ⟨u, hu, d⟩ := d j i ji
      exact if_neg fun c => d ((mul_inv_eq_one₀ ((k i).1.ne hu)).1 (c u hu))
    · simp
    · intro u hu; simp only [one_mul, e u hu, Finset.sum_mul, mul_assoc]
    · intro u hu v hv; simp only [one_mul, h'.inv hu hv, (k i).1.2 u hu v (le hv), (k i).2 v hv, mul_one]
  have i : (∑ i, ee U U' r (L i)) * ∑ i, ee U U' r (L i) = ∑ i, ee U U' r (L i) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ ji => ee_mul_ee_eq_zero_of_ne N le h (k i) (k j) (d i j ji.symm)) (by simp)]
    exact (h'.tw (k i)).idem
  refine (sub_eq_zero.1 (idem_zero _ ?_ ?_)).symm
  · simp [mul_sub, sub_mul, i]
  · have := e 1 U.one_mem
    rw [h.one] at this
    simp [Matrix.trace_sub, this, Matrix.trace_sum, t, (k _).1.1]
end pj
end SolubleTowers.DeepCharacterCliffordTheory
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
abbrev PrimeIndexedFunctionSystem : Type := Ideal Zb → G → ℂ
section defs
variable {F K : Fld} [NumberField F] [NumberField K]
def wS (A : Isob K) : PrimeIndexedFunctionSystem := fun P => if hP : P.IsMaximal then LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) A else 0
def IndS (F K : Fld) (Θ : PrimeIndexedFunctionSystem) : PrimeIndexedFunctionSystem := fun P g => ∑ᶠ t : Gal F ⧸ (Gal K).subgroupOf (Gal F),
  Θ ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * g * (t.out : G))
def CharacterSystemRestriction (K : Fld) (Θ : PrimeIndexedFunctionSystem) : PrimeIndexedFunctionSystem := fun P => restrictConjCharacter (WW K P) 1 (Θ P)
def cS (K : Fld) (ψ : Gal K →* ℂˣ) : PrimeIndexedFunctionSystem := fun P => if P.IsMaximal then restrictConjCharacter (WW K P) 1 (subgroupExtendByZero₃ fun g => (ψ g : ℂ)) else 0
variable (K) in
def IsCharacterSystem (m : ℕ) (Θ : PrimeIndexedFunctionSystem) : Prop := (∀ P hP, LocalLanglandsCorrespondence.IC (PolarisedDeformation.pt K P hP) m (Θ P)) ∧ (∀ P, ¬ P.IsMaximal → Θ P = 0) ∧
  ∀ s ∈ Gal K, ∀ P g, Θ (s • P) (s * g * s⁻¹) = Θ P g
def IsExactInduction (F : Fld) [NumberField F] (B : Isob K) (A : Isob F) : Prop := AutomorphicTensorProduct.Unit A ∧ wS A = IndS F K (wS B)
def IsExactBaseChange₂ (K : Fld) [NumberField K] (A : Isob F) (A' : Isob K) : Prop := AutomorphicTensorProduct.Unit A' ∧ wS A' = CharacterSystemRestriction K (wS A)
def IsExactTensor (X Z B : Isob K) : Prop := AutomorphicTensorProduct.Unit B ∧ wS B = wS X * wS Z
variable (F K) in
def AIx : Prop := ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A, IsExactInduction F B A
variable (F K) in
def BCx : Prop := ∀ A : Isob F, AutomorphicTensorProduct.Unit A → ∃ A', IsExactBaseChange₂ K A A'
variable (K) in
def TPx : Prop := ∀ X Z : Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → CMBaseChange.IsTemperedAlmostEverywhere₃ X → ∃ B, IsExactTensor X Z B
def LevAt (F N : Fld) (Θ : PrimeIndexedFunctionSystem) (P : Ideal Zb) : Prop := ∀ t ∈ Gal F, ∀ u ∈ Ine (t • P) ⊓ Gal N, ∀ g, Θ (t • P) (g * u) = Θ (t • P) g
def Deep (F N : Fld) {K : Fld} (ψ : Gal K →* ℂˣ) (P : Ideal Zb) : Prop := ∀ t ∈ Gal F, ∀ t' ∈ Gal F, t⁻¹ * t' ∉ Gal K →
  ∃ u ∈ Ine P ⊓ Gal N, subgroupExtendByZero₃ (fun g => (ψ g : ℂ)) (t⁻¹ * u * t) ≠ subgroupExtendByZero₃ (fun g => (ψ g : ℂ)) (t'⁻¹ * u * t')
def Lvl (F K N : Fld) : Prop := FiniteDimensional ℚ N ∧ GalOver F N ∧ K ≤ N
def InvPart (N : Fld) (P : Ideal Zb) (θ θ' : G → ℂ) : Prop := ∀ N' : Fld, FiniteDimensional ℚ N' → GalOver N N' →
  (∀ u ∈ Ine P ⊓ Gal N', ∀ g, θ (g * u) = θ g) → ∀ g, ((Ine P ⊓ Gal N').relIndex (Ine P ⊓ Gal N) : ℂ) * θ' g =
    ∑ᶠ u : (Ine P ⊓ Gal N : Subgroup G) ⧸ (Ine P ⊓ Gal N').subgroupOf (Ine P ⊓ Gal N), θ (g * (u.out : G))
def G0 (p : ℕ) (χ : Hecke K) : Prop := UH χ ∧ ∀ w (ζ : ℂˣ), ζ ^ p = 1 → χ.co w ζ = 1
end defs
def ExactLiftsUpToDegree (n : ℕ) : Prop := ∀ (F M K K' : Fld) [NumberField F] [NumberField M] [NumberField K] [NumberField K'], IsTowerOverCMField F → SolStep F M →
  F.relfinrank M < n → F ≤ K → K ≤ K' → K' ≤ M → AIx K K' ∧ BCx K K' ∧ TPx K
def ForallFieldExtensions (P : ∀ (F K : Fld) [NumberField F] [NumberField K], F ≤ K → Prop) : Prop :=
  ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), P F K h
def WsA : Prop := ∀ (K : Fld) [NumberField K] (A B : Isob K), IsCharacterSystem K (rank A) (wS A) ∧ wS (A + B) = wS A + wS B ∧
  wS (dualI A) = (fun P => LocalLanglandsCorrespondence.dv (wS A P)) ∧ (∀ (ψ : Gal K →* ℂˣ) (η : Hecke K), HasFiniteLevel₅ ψ → AutomorphicRepresentationsGL.IsArt ψ η → wS (twI η A) = wS A * cS K ψ) ∧
  (∀ η : Hecke K, wS (twI η A) = wS A * LocalLanglandsCorrespondence.hq η ∧ wS (CMBaseChange.heckeCharIsobaric η) = LocalLanglandsCorrespondence.hq η) ∧
  (∀ P hP, wS A P = wS B P ↔ isobaricSupport A (PolarisedDeformation.pt K P hP).v = isobaricSupport B (PolarisedDeformation.pt K P hP).v) ∧
  ∀ (s : G) (σ : K ≃+* K), (∀ a : K, (σ a : Qb) = s a) → ∀ P g, wS (cjI σ A) P g = wS A (s • P) (s * g * s⁻¹)
def ExactLiftsAreWeakLifts : Prop := ForallFieldExtensions fun F K _ _ h => ∀ (A : Isob F) (B : Isob K), (AutomorphicTensorProduct.Unit B → IsExactInduction F B A → IsWeakAutomorphicInduction h B A) ∧ (AutomorphicTensorProduct.Unit A → IsExactBaseChange₂ K A B → WBC h A B) ∧
  ∀ X Z : Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → CMBaseChange.IsTemperedAlmostEverywhere₃ X → IsExactTensor X Z B → IsWeakTensorProduct₂ X Z B
def SyA : Prop := ForallFieldExtensions fun F K _ _ h => ∀ (m m' : ℕ) (Θ Θ' : PrimeIndexedFunctionSystem), (IsCharacterSystem K m Θ → IsCharacterSystem F (m * F.relfinrank K) (IndS F K Θ) ∧
    (IsCharacterSystem F m' Θ' → IndS F K (Θ * CharacterSystemRestriction K Θ') = IndS F K Θ * Θ') ∧ (IsCharacterSystem K m' Θ' → IsCharacterSystem K (m + m') (Θ + Θ') ∧ IsCharacterSystem K (m * m') (Θ * Θ') ∧
      IndS F K (Θ + Θ') = IndS F K Θ + IndS F K Θ') ∧
    (∀ P, P.IsMaximal → ∀ N₀ : Fld, FiniteDimensional ℚ N₀ → ∃ N, Lvl F K N ∧ N₀ ≤ N ∧ LevAt F N Θ P) ∧
    (∀ (F₁ : Fld) [NumberField F₁], GalOver F F₁ → (∀ g ∈ Gal F, ∃ a ∈ Gal K, a⁻¹ * g ∈ Gal F₁) →
      CharacterSystemRestriction F₁ (IndS F K Θ) = IndS F₁ (K ⊔ F₁) (CharacterSystemRestriction (K ⊔ F₁) Θ))) ∧
  (IsCharacterSystem F m Θ → IsCharacterSystem K m (CharacterSystemRestriction K Θ)) ∧ (∀ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ → IsCharacterSystem K 1 (cS K ψ)) ∧
  ∀ (K' : Fld) [NumberField K'], K ≤ K' → (IsCharacterSystem K' m Θ → IndS F K (IndS K K' Θ) = IndS F K' Θ) ∧ CharacterSystemRestriction K' (CharacterSystemRestriction K Θ) = CharacterSystemRestriction K' Θ
def DeepEx : Prop := ForallFieldExtensions fun F K _ _ h => ∀ (N : Fld) (T : Finset (Ideal Zb)), Lvl F K N → (∀ P ∈ T, P.IsMaximal) →
  ∃ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ ∧ ∀ P ∈ T, Deep F N ψ P
def CliffU : Prop := ForallFieldExtensions fun F K _ _ h => ∀ (N : Fld) (ψ : Gal K →* ℂˣ) (P : Ideal Zb) (m m' : ℕ) (Θ Θ' : PrimeIndexedFunctionSystem), Lvl F K N → HasFiniteLevel₅ ψ → P.IsMaximal →
  Deep F N ψ P → IsCharacterSystem K m Θ → IsCharacterSystem K m' Θ' → LevAt F N Θ P → LevAt F N Θ' P →
  IndS F K (Θ * cS K ψ) P = IndS F K (Θ' * cS K ψ) P → ∀ t ∈ Gal F, Θ (t • P) = Θ' (t • P)
def CliffE : Prop := ForallFieldExtensions fun F K _ _ h => ∀ (F₁ N : Fld) [NumberField F₁] [NumberField (K ⊔ F₁ : Fld)] (ψ : Gal K →* ℂˣ) (P : Ideal Zb) (m n : ℕ)
  (V Θ₁ : PrimeIndexedFunctionSystem), GalOver F F₁ → (∀ g ∈ Gal F, ∃ a ∈ Gal K, a⁻¹ * g ∈ Gal F₁) → Lvl F (K ⊔ F₁) N → HasFiniteLevel₅ ψ → P.IsMaximal → Deep F N ψ P →
  IsCharacterSystem F n V → IsCharacterSystem (K ⊔ F₁) m Θ₁ → LevAt F N Θ₁ P → CharacterSystemRestriction F₁ V = IndS F₁ (K ⊔ F₁) (Θ₁ * cS K ψ) →
  ∃ Θ : PrimeIndexedFunctionSystem, (∀ t ∈ Gal F, ∀ hP, LocalLanglandsCorrespondence.IC (PolarisedDeformation.pt K (t • P) hP) m (Θ (t • P)) ∧ restrictConjCharacter (WW (K ⊔ F₁) (t • P)) 1 (Θ (t • P)) = Θ₁ (t • P) ∧
    ∀ s ∈ Gal K, ∀ g, Θ (s • t • P) (s * g * s⁻¹) = Θ (t • P) g) ∧ LevAt F N Θ P ∧ IndS F K (Θ * cS K ψ) P = V P
def InvariantsOfInductionProduct : Prop := ForallFieldExtensions fun F K _ _ h => ∀ (N : Fld) (ψ : Gal K →* ℂˣ) (P : Ideal Zb) (m m' : ℕ) (Θ Θ' : PrimeIndexedFunctionSystem), Lvl F K N → HasFiniteLevel₅ ψ → P.IsMaximal →
  Deep F N ψ P → IsCharacterSystem K m Θ → IsCharacterSystem K m' Θ' → LevAt F N Θ P → LevAt F N Θ' P →
  InvPart N P (IndS F K (Θ * cS K ψ) P * IndS F K (Θ' * cS K ψ⁻¹) P) (IndS F K (Θ * Θ') P)
def VirtualRealizationExact : Prop := ∀ (F : Fld) [NumberField F] (A : Isob F) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F)), IsTowerOverCMField F →
  LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
def WeakCyclicLiftsExact₂ : Prop := Cyc fun k k' _ _ _ _ _ _ C => IsTowerOverCMField k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → IsExactBaseChange₂ k' A A') ∧ (IsWeakAutomorphicInduction C.le A' A → IsExactInduction k A' A)
def WeakTensorProductsExact : Prop := ∀ (F : Fld) [NumberField F], IsTowerOverCMField F → TPx F
def IsFlatSystem (F K K₁ : Fld) [NumberField F] [NumberField K] [NumberField K₁] (S₁ : Isob K₁) (Θ : PrimeIndexedFunctionSystem) : Prop := IsCharacterSystem K (rank S₁) Θ ∧
  CharacterSystemRestriction K₁ Θ = wS S₁ ∧ ∀ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ → ∃ y : Isob F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS F K (Θ * cS K ψ)
def RealizesInducedTensor (F : Fld) [NumberField F] {K : Fld} [NumberField K] (h : F ≤ K) (S : CF K) (Θ : PrimeIndexedFunctionSystem) (σ : CF K) : Prop := ∃ Z : Isob F, AutomorphicTensorProduct.Unit Z ∧
  wS Z = IndS F K (Θ * wS {σ}) ∧ ∀ φ, isobaricInfinitesimalCharacter Z φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ),
    (isobaricInfinitesimalCharacter {S} φ').bind fun a => (isobaricInfinitesimalCharacter {σ} φ').map (a + ·)
def CvS (P : ∀ (F K : Fld) [NumberField F] [NumberField K], F ≤ K → ℕ → CF K → PrimeIndexedFunctionSystem → Prop) : Prop :=
  Cyc fun K K₁ _ _ p _ _ _ C => ∀ (F : Fld) [NumberField F] (h : F ≤ K) (S : CF K) (S₁ : Isob K₁) (Θ : PrimeIndexedFunctionSystem), IsTowerOverCMField F → Adm K → S.f.Unitary →
    AutomorphicTensorProduct.Unit S₁ → WBC C.le {S} S₁ → IsFlatSystem F K K₁ S₁ Θ → P F K h p S Θ
def IsAutomorphicAwayFrom {K : Fld} [NumberField K] (Θ : PrimeIndexedFunctionSystem) (T : Finset (AutomorphicTensorProduct.Pl K)) : Prop := ∃ (U : Finset (AutomorphicTensorProduct.Pl K)) (A : Isob K), Disjoint U T ∧
  ∀ P hP, (PolarisedDeformation.pt K P hP).v ∉ U → wS A P = Θ P
def Conv : Prop := CvS fun F K _ _ h _ S Θ => 2 ≤ S.rk →
  (∀ σ : CF K, σ.f.Unitary → σ.rk + 1 = S.rk → CMBaseChange.IsTemperedAlmostEverywhere₃ {σ} → RealizesInducedTensor F h S Θ σ) → ∀ T : Finset (AutomorphicTensorProduct.Pl K), IsAutomorphicAwayFrom Θ T
def ConverseTheoremRankOne : Prop := CvS fun F K _ _ h p S Θ => S.rk = 1 →
  (∀ χ : Hecke K, G0 p χ → RealizesInducedTensor F h S Θ (cf χ.cusp one_pos)) → ∀ T : Finset (AutomorphicTensorProduct.Pl K), IsAutomorphicAwayFrom Θ T
def RtU : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K') (p : ℕ) (χ : Hecke K), p.Prime → G0 p χ → IsTotallyComplex K →
  (∀ P hP, χ.Unr (PolarisedDeformation.pt K P hP).v ∨ ∃ b, 0 < b ∧ (Dec P ⊓ Gal K').relIndex (Dec P ⊓ Gal K) = p ^ b) →
  ∃ φ : Hecke K', UH φ ∧ ∀ a, φ.χ a ^ p = (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ a
end SolubleTowers.N
end
end
section
open NumberField Filter Topology WithZero
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemCompactness
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement Xc
theorem cpt (hA : CompactAbelianCharacterExtension) {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    (p : ℕ) (ω : A →* Circle) (c : Continuous ω) (h : ∀ a, a ^ p = 1 → ω a = 1) :
    ∃ χ : A →* Circle, Continuous χ ∧ ∀ a, χ a ^ p = ω a := by
  let f : A →* A := powMonoidHom p
  have fc : Continuous f := continuous_id.pow p
  have rc : Continuous f.rangeRestrict := fc.subtype_mk _
  let μ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨ω, fun a ha => h a (congrArg Subtype.val ha)⟩
  have hμ : ∀ a, μ (f.rangeRestrict a) = ω a := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  have q : IsQuotientMap f.rangeRestrict := rc.isClosedMap.isQuotientMap rc f.rangeRestrict_surjective
  obtain ⟨χ, c1, e⟩ := hA A f.range μ (isCompact_range fc).isClosed
    (q.continuous_iff.2 (by rw [show μ ∘ f.rangeRestrict = ω from funext hμ]; exact c))
  exact ⟨χ, c1, fun a => by rw [← map_pow, ← hμ, ← e]; rfl⟩
theorem exists_character_root_compact_quotient (hA : CompactAbelianCharacterExtension) {X : Type} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] (Λ : Subgroup X)
    [CompactSpace (X ⧸ Λ)] [T2Space (X ⧸ Λ)] (p : ℕ) (m : X →* Circle) (c : Continuous m) (h0 : ∀ a ∈ Λ, m a = 1)
    (h : ∀ a, a ^ p ∈ Λ → m a = 1) : ∃ χ : X ⧸ Λ →* Circle, Continuous χ ∧ ∀ a : X, χ a ^ p = m a := by
  obtain ⟨χ, c₁, e₁⟩ := cpt hA p (QuotientGroup.lift Λ m h0) ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 c)
    fun a ha => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      exact h x ((QuotientGroup.eq_one_iff _).1 ha)
  exact ⟨χ, c₁, fun a => e₁ a⟩
variable {K : Type} [Field K] [NumberField K]
theorem exists_unitary_hecke_root (hA : CompactAbelianCharacterExtension) {p : ℕ} (hp : 0 < p) (ω : Hecke K) (hn : ∀ a, ‖(ω.χ a : ℂ)‖ = 1)
    (h : ∀ x u, x ^ p = principalIdele₂ K u → ω.χ x = 1) :
    ∃ φ : Hecke K, (∀ a, ‖(φ.χ a : ℂ)‖ = 1) ∧ ∀ a, φ.χ a ^ p = ω.χ a := by
  let m : I1 K →* Circle := toC (ω.χ.comp (I1 K).subtype) fun g => hn _
  have mc : Continuous m := continuous_toCircle_character _ _ (ω.cont.comp continuous_subtype_val)
  obtain ⟨χ₁, c₁, e₁⟩ := exists_character_root_compact_quotient hA (Λ1 K) p m mc (by
    rintro x ⟨a, e⟩
    exact Circle.ext (congrArg Units.val ((congrArg ω.χ e.symm).trans (ω.triv a)))) (by
    rintro x ⟨u, e⟩
    exact Circle.ext (congrArg Units.val (h x u e.symm)))
  let φ : Hecke K := Hecke.mk' (fun x => (χ₁ (nI x : I1 K ⧸ Λ1 K) : ℂ) * (ω.χ (aI (lg x / dK K / p)) : ℂ))
    ((coe_cont.comp (c₁.comp (QuotientGroup.continuous_mk.comp continuous_normOneProjection₄))).mul
      (Units.continuous_val.comp (ω.cont.comp (continuous_archimedeanScalarIdele.comp ((continuous_logIdeleNorm.div_const _).div_const _)))))
    (fun x y => by
      rw [map_mul, QuotientGroup.mk_mul, map_mul, Circle.coe_mul, logIdeleNorm_mul₂, add_div, add_div, archimedeanScalarIdele_add, map_mul,
        Units.val_mul]; ring)
    (fun a => by
      rw [(QuotientGroup.eq_one_iff _).2 (nI_ratI_mem_Lambda1 a), map_one, Circle.coe_one, logIdeleNorm_principal]; simp [archimedeanScalarIdele_zero])
  have φv : ∀ x, (φ.χ x : ℂ) = (χ₁ (nI x : I1 K ⧸ Λ1 K) : ℂ) * (ω.χ (aI (lg x / dK K / p)) : ℂ) := fun x => rfl
  refine ⟨φ, fun a => by rw [φv, norm_mul, hn, Circle.norm_coe, one_mul], fun a => Units.ext ?_⟩
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Units.val_pow_eq_pow_val, φv, mul_pow, ← Circle.coe_pow, e₁, ← Units.val_pow_eq_pow_val, ← map_pow,
    ← aI_nat_mul_eq_pow, mul_div_cancel₀ _ p0]
  show (ω.χ (aI _ * a) : ℂ) * _ = _
  rw [← Units.val_mul, ← map_mul, aI_neg_eq_inv, mul_right_comm, inv_mul_cancel, one_mul]
theorem inf_one [IsTotallyComplex K] (χ : Hecke K) {p : ℕ} (h : ∀ w (ζ : ℂˣ), ζ ^ p = 1 → χ.co w ζ = 1)
    (z : IdeleGroup₃ K) (hz : z ^ p = 1) (h2 : z.2 = 1) : χ.χ z = 1 := by
  have : IsEmpty (RP K) :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
  obtain ⟨⟨x, y⟩, t⟩ := z
  obtain rfl : t = 1 := h2
  obtain rfl : x = 1 := Subsingleton.elim _ _
  let j : (CP K → ℂˣ) →* ℂˣ := χ.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))
  show j y = 1
  rw [← Finset.univ_prod_mulSingle y, map_prod]
  exact Finset.prod_eq_one fun w _ => h w (y w) (congrFun (congrArg (fun z : IdeleGroup₃ K => z.1.2) hz) w)
end SolubleTowers.SystemCompactness
namespace SolubleTowers.N
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement CharacterRoots SystemCompactness
theorem rtU (hA : CompactAbelianCharacterExtension) : RtU := fun K K' _ _ h p χ hp h0 tc H => by
  let _ := (incl h).toAlgebra
  let ω := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ
  have ωv : ∀ a, ω.χ a = χ.χ (nmI K a) := fun a => rfl
  have fin : ∀ v (ζ : (F.FinitePlaceCompletion v)ˣ), ζ ^ p = 1 → ω.loc v ζ = 1 := fun v ζ hζ => by
    obtain ⟨P, hP, rfl⟩ : ∃ P hP, (ptk K' P hP).v = v :=
      ⟨_, (ptV K' v).max, IsDedekindDomain.HeightOneSpectrum.ext (ptV K' v).ov⟩
    have l := LocalCoefficients.BaseChangeRankOne.lePt h P hP
    rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc, MonoidHom.comp_apply]
    have hc : LocalCoefficients.BaseChangeRankOne.nmP _ _ l.1 ζ ^ p = 1 := by rw [← map_pow, hζ, map_one]
    rcases H P hP with H | ⟨b, b0, H⟩
    · refine H _ ?_
      have := congrArg (fun a : (ptk K P hP).Kˣ => ‖(a : (ptk K P hP).K)‖) hc
      simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 this
    · have n := LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l ζ
      have ex : ∃ f, (ptk K P hP).IsExt (ptk K' P hP) f := (F.ext _ _ l).exists
      rw [Pt.nm, dif_pos ex, @norm_root _ _ _ _ ex.choose.toAlgebra p b hp b0
        ((locDeg l ex.choose_spec).trans H) _ (by rw [← Units.val_pow_eq_pow_val, hζ]; rfl)] at n
      exact (congrArg _ (Units.val_eq_one.1 n)).trans (map_one _)
  refine exists_unitary_hecke_root hA hp.pos ω (fun a => h0.1 _) fun x u hx => ?_
  obtain ⟨T, -, hT⟩ := B.exists_pow_eq_of_local_pow (chebotarev ClassFieldsTheory.chebotarev_holds₂) K' ∅ hp
  have e : ∀ v, CharactersWithLocalConditions.loc v u = evI v x ^ p := fun v => by
    rw [← map_pow, hx]; exact (ideleComponent_principalIdele₂ v u).symm
  obtain ⟨b, rfl⟩ := hT u (fun v _ => by
    rw [ord_eq, dvd_neg, e, Units.val_pow_eq_pow_val, map_pow, log_pow]
    exact Dvd.intro _ rfl) fun t _ => ⟨_, e t⟩
  have hy : (x * (principalIdele₂ K' b)⁻¹) ^ p = 1 := by rw [mul_pow, hx, map_pow, inv_pow, mul_inv_cancel]
  have key : ω.χ (x * (principalIdele₂ K' b)⁻¹) = 1 := by
    generalize x * (principalIdele₂ K' b)⁻¹ = y at hy
    rw [LocalCoefficients.BaseChangeRankOne.split, LocalCoefficients.BaseChangeRankOne.fin_prod ω ∅ _ fun v _ => fin v _ (by rw [← map_pow, hy, map_one]),
      Finset.prod_empty, mul_one, ωv]
    refine inf_one χ h0.2 _ ?_ (by rw [relativeIdeleNorm_finite, map_one])
    rw [← map_pow, show ((y.1, 1) : IdeleGroup₃ K') ^ p = 1 from Prod.ext (show (y ^ p).1 = 1 from congrArg Prod.fst hy) (one_pow _), map_one]
  rwa [map_mul, map_inv, ω.triv b, inv_one, mul_one] at key
end SolubleTowers.N
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.DeepCharacterCliffordTheory
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement SolubleTowers.N
variable {F K N N' : Fld} {ψ : Gal K →* ℂˣ} {P Q : Ideal Zb} {s t t' g u : G} {Θ Θ' : PrimeIndexedFunctionSystem}
abbrev InertiaOfLevel (N : Fld) (P : Ideal Zb) : Subgroup G := Ine P ⊓ Gal N
abbrev p0 (ψ : Gal K →* ℂˣ) : G → ℂ := subgroupExtendByZero₃ fun g => (ψ g : ℂ)
def lam (ψ : Gal K →* ℂˣ) (t u : G) : ℂ := p0 ψ (t⁻¹ * u * t)
def tm (Θ : PrimeIndexedFunctionSystem) (P : Ideal Zb) (g t : G) : ℂ := Θ (t⁻¹ • P) (t⁻¹ * g * t)
def Eqv (H : Subgroup G) (Θ : PrimeIndexedFunctionSystem) : Prop := ∀ s ∈ H, ∀ P g, Θ (s • P) (s * g * s⁻¹) = Θ P g
theorem p0_mu : IsMultiplicativeOn₂ (Gal K) (p0 ψ) := ⟨by
  simp only [subgroupExtendByZero₃, dif_pos (one_mem (Gal K))]; exact congrArg Units.val (map_one ψ), fun a ha b hb => by
  simp only [subgroupExtendByZero₃, dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
  rw [← Units.val_mul, ← map_mul]; rfl⟩
theorem p0_inv (g : G) : p0 ψ⁻¹ g = (p0 ψ g)⁻¹ := by simp only [subgroupExtendByZero₃]; split_ifs <;> simp
theorem mx (h : P.IsMaximal) (s : G) : (s • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
theorem mem_gal_iff_conj_mem₃ (h : GalOver F N) (hs : s ∈ Gal F) (a : G) : a ∈ Gal N ↔ s * a * s⁻¹ ∈ Gal N :=
  ⟨h.2 s hs a, fun k => by simpa [mul_assoc] using h.2 _ (inv_mem hs) _ k⟩
theorem mem_inertiaOfLevel_iff_conj_mem (h : GalOver F N) (hs : s ∈ Gal F) (a : G) : a ∈ InertiaOfLevel N P ↔ s * a * s⁻¹ ∈ InertiaOfLevel N (s • P) := by
  simp only [Subgroup.mem_inf, mem_Ine_smul, ← mem_gal_iff_conj_mem₃ h hs]; simp [mul_assoc]
theorem u_cj' (h : GalOver F N) (ht : t ∈ Gal F) (hu : u ∈ InertiaOfLevel N P) : t⁻¹ * u * t ∈ InertiaOfLevel N (t⁻¹ • P) := by
  simpa using (mem_inertiaOfLevel_iff_conj_mem h (inv_mem ht) u).1 hu
theorem lam_mu (L : Lvl F K N) (ht : t ∈ Gal F) : IsMultiplicativeOn₂ (InertiaOfLevel N P) (lam ψ t) := ⟨by simp [lam, p0_mu.1], fun a ha b hb => by
  rw [lam, lam, lam, ← p0_mu.2 _ (Gal_anti L.2.2 (u_cj' L.2.1 ht ha).2) _ (Gal_anti L.2.2 (u_cj' L.2.1 ht hb).2)]
  congr 1; group⟩
theorem lam_eq (L : Lvl F K N) (ht : t ∈ Gal F) (k : t⁻¹ * t' ∈ Gal K) (hu : u ∈ InertiaOfLevel N P) : lam ψ t u = lam ψ t' u := by
  rw [lam, lam, ← p0_mu.cls (inv_mem k) (Gal_anti L.2.2 (u_cj' L.2.1 ht hu).2)]
  congr 1; group
theorem deep_iff (L : Lvl F K N) (D : Deep F N ψ P) (ht : t ∈ Gal F) (ht' : t' ∈ Gal F) :
    (∀ u ∈ InertiaOfLevel N P, lam ψ t u * (lam ψ t' u)⁻¹ = 1) ↔ t⁻¹ * t' ∈ Gal K := by
  refine ⟨fun h => by_contra fun c => ?_, fun k u hu => ?_⟩
  · obtain ⟨u, hu, d⟩ := D t ht t' ht' c
    exact d ((mul_inv_eq_one₀ ((lam_mu L ht').ne hu)).1 (h u hu))
  · rw [lam_eq L ht k hu, mul_inv_cancel₀ ((lam_mu L ht').ne hu)]
theorem Eqv.tm {H : Subgroup G} (e : Eqv H Θ) (k : t⁻¹ * t' ∈ H) : tm Θ P g t = tm Θ P g t' := by
  rw [DeepCharacterCliffordTheory.tm, DeepCharacterCliffordTheory.tm, ← e _ (inv_mem k), smul_smul]
  congr 1
  · congr 1; group
  · group
theorem Eqv.mul {H : Subgroup G} (e : Eqv H Θ) (e' : Eqv H Θ') : Eqv H (Θ * Θ') := fun s hs P g => by
  simp only [Pi.mul_apply, e s hs, e' s hs]
theorem pick {H L L' : Subgroup G} [Fintype (H ⧸ L'.subgroupOf H)] (d : G → ℂ) (hL : ∀ a ∈ H, a ∈ L ↔ a ∈ L') (ht : t ∈ H)
    (hd : ∀ a, a⁻¹ * t ∈ L' → d a = d t) : (∑ i : H ⧸ L'.subgroupOf H, if (i.out : G)⁻¹ * t ∈ L then d i.out else 0) = d t := by
  have k := q_eq (QuotientGroup.out_eq' (QuotientGroup.mk ⟨t, ht⟩ : H ⧸ L'.subgroupOf H))
  rw [Finset.sum_eq_single (QuotientGroup.mk ⟨t, ht⟩), if_pos ((hL _ (mul_mem (inv_mem (Subtype.prop _)) ht)).2 k), hd _ k]
  · intro i _ c
    refine if_neg fun j => c ?_
    rw [← i.out_eq]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ((hL _ (mul_mem (inv_mem (Subtype.prop _)) ht)).1 j))
  · simp
theorem fiU (h : FiniteDimensional ℚ N') (U : Subgroup G) (le : U ≤ Ine P) : ((InertiaOfLevel N' P).subgroupOf U).FiniteIndex :=
  haveI := finiteIndex_gal_of_finiteDimensional N'
  Subgroup.finiteIndex_of_le (H := (Gal N').subgroupOf U) fun a ha => ⟨le a.2, ha⟩
theorem ind_sum {F₁ K₁ : Fld} [Fintype (Gal F₁ ⧸ (Gal K₁).subgroupOf (Gal F₁))] :
    IndS F₁ K₁ Θ P g = ∑ i : Gal F₁ ⧸ (Gal K₁).subgroupOf (Gal F₁), tm Θ P g i.out := finsum_eq_sum_of_fintype _
variable [NumberField F] [NumberField K]
abbrev ft (F K : Fld) [NumberField K] : Fintype (Gal F ⧸ (Gal K).subgroupOf (Gal F)) := haveI := finiteIndex_gal_of_finiteDimensional K; Fintype.ofFinite _
theorem u_le (hP : P.IsMaximal) (h : K ≤ N) : InertiaOfLevel N P ≤ WW K P := (inf_le_inf_left _ (Gal_anti h)).trans (weil.le (PolarisedDeformation.pt K P hP)).1
theorem w_le (hP : P.IsMaximal) : WW K P ≤ Dec P ⊓ Gal K := (weil.le (PolarisedDeformation.pt K P hP)).2
theorem w_sub (hP : P.IsMaximal) (h : F ≤ K) : WW K P = WW F P ⊓ Gal K := (weil.sub (PolarisedDeformation.pt F P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩).1
theorem mem_weilGroup_smul_iff (hP : P.IsMaximal) (hs : s ∈ Gal K) : g ∈ WW K (s • P) ↔ s⁻¹ * g * s ∈ WW K P := (weil.conj (PolarisedDeformation.pt K P hP) s g hs).1
theorem cS_of (hP : P.IsMaximal) (hg : g ∈ WW K P) : cS K ψ P g = p0 ψ g := by simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem cS_not (hg : g ∉ WW K P) : cS K ψ P g = 0 := by
  simp only [cS]; split_ifs <;> simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem cS_cc (hP : P.IsMaximal) (hg : g ∈ WW K P) : cS K ψ P g * cS K ψ⁻¹ P g = 1 := by
  rw [cS_of hP hg, cS_of hP hg, p0_inv, mul_inv_cancel₀ (p0_mu.ne (w_le hP hg).2)]
theorem cS_mul (hP : P.IsMaximal) (hu : u ∈ WW K P) : cS K ψ P (g * u) = cS K ψ P g * p0 ψ u := by
  by_cases hg : g ∈ WW K P
  · rw [cS_of hP hg, cS_of hP (mul_mem hg hu), p0_mu.2 _ (w_le hP hg).2 _ (w_le hP hu).2]
  · rw [cS_not hg, cS_not (by rwa [mul_mem_cancel_right hu]), zero_mul]
theorem cS_eqv : Eqv (Gal K) (cS K ψ) := fun s hs P g => by
  by_cases hP : P.IsMaximal
  · have e : s * g * s⁻¹ ∈ WW K (s • P) ↔ g ∈ WW K P := by rw [mem_weilGroup_smul_iff hP hs]; simp [mul_assoc]
    by_cases hg : g ∈ WW K P
    · rw [cS_of hP hg, cS_of (mx hP s) (e.2 hg), p0_mu.cls hs (w_le hP hg).2]
    · rw [cS_not hg, cS_not (mt e.1 hg)]
  · have : ¬ (s • P).IsMaximal := fun h => hP (by simpa using mx h s⁻¹)
    simp [cS, hP, this]
theorem tm_mul_right_eq_mul_lam (L : Lvl F K N) (hP : P.IsMaximal) (l : LevAt F N Θ P) (ht : t ∈ Gal F) (hu : u ∈ InertiaOfLevel N P) :
    tm (Θ * cS K ψ) P (g * u) t = tm (Θ * cS K ψ) P g t * lam ψ t u := by
  have k := u_cj' L.2.1 ht hu
  rw [tm, tm, show t⁻¹ * (g * u) * t = t⁻¹ * g * t * (t⁻¹ * u * t) by group]
  simp only [Pi.mul_apply]
  rw [l _ (inv_mem ht) _ k, cS_mul (mx hP _) (u_le (mx hP _) L.2.2 k), lam]; ring
theorem ind_u {F₁ K₁ : Fld} [Fintype (Gal F₁ ⧸ (Gal K₁).subgroupOf (Gal F₁))] (L : Lvl F K N) (hP : P.IsMaximal) (l : LevAt F N Θ P)
    (h : F ≤ F₁) (hu : u ∈ InertiaOfLevel N P) : IndS F₁ K₁ (Θ * cS K ψ) P (g * u) =
      ∑ i : Gal F₁ ⧸ (Gal K₁).subgroupOf (Gal F₁), tm (Θ * cS K ψ) P g i.out * lam ψ i.out u := by
  rw [ind_sum]; exact Finset.sum_congr rfl fun i _ => tm_mul_right_eq_mul_lam L hP l (Gal_anti h i.out.2) hu
theorem characterSystem_eq_zero_of_notMem {m : ℕ} (h : IsCharacterSystem K m Θ) (hP : P.IsMaximal) (hg : g ∉ WW K P) : Θ P g = 0 := by
  obtain ⟨ρ, -, e⟩ := h.1 P hP
  rw [e]; exact dif_neg hg
theorem characterSystem_apply_one {m : ℕ} (h : IsCharacterSystem K m Θ) (hP : P.IsMaximal) : Θ P 1 = m := by
  obtain ⟨ρ, -, e⟩ := h.1 P hP
  rw [e, ch, subgroupExtendByZero₃, dif_pos (one_mem _)]; exact (congrArg Matrix.trace (map_one ρ)).trans (by simp)
theorem cliffU : CliffU := by
  intro F K _ _ h N ψ P m m' Θ Θ' L _ hP D S S' l l' e t ht
  let _ := ft F K
  funext g
  by_cases hg : g ∈ WW K (t • P)
  swap
  · rw [characterSystem_eq_zero_of_notMem S (mx hP t) hg, characterSystem_eq_zero_of_notMem S' (mx hP t) hg]
  have ht' := inv_mem ht
  let d := fun a => tm (Θ * cS K ψ) P (t⁻¹ * g * t) a - tm (Θ' * cS K ψ) P (t⁻¹ * g * t) a
  have c := coef (ι := Gal F ⧸ (Gal K).subgroupOf (Gal F)) (fun i => d i.out) (fun i u => lam ψ i.out u * (lam ψ t⁻¹ u)⁻¹)
    (fun i => (lam_mu (P := P) L i.out.2).mul (lam_mu L ht').inv) 0 fun u hu => by
      have := congrFun e (t⁻¹ * g * t * u)
      rw [ind_u L hP l le_rfl hu, ind_u L hP l' le_rfl hu] at this
      simp only [d, sub_mul, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul] at this ⊢
      rw [this, sub_self]
  simp only [deep_iff L D (Subtype.prop _) ht'] at c
  rw [pick d (fun _ _ => Iff.rfl) ht' fun a k => by
    simp only [d, (Eqv.mul S.2.2 cS_eqv).tm k, (Eqv.mul S'.2.2 cS_eqv).tm k]] at c
  have e1 : t⁻¹⁻¹ * (t⁻¹ * g * t) * t⁻¹ = g := by group
  simp only [d, tm, e1] at c
  simp only [inv_inv, Pi.mul_apply, ← sub_mul] at c
  exact sub_eq_zero.1 ((mul_eq_zero.1 c.symm).resolve_right (left_ne_zero_of_mul_eq_one (cS_cc (mx hP t) hg)))
theorem invariantsOfInductionProduct_holds : InvariantsOfInductionProduct := by
  intro F K _ _ h N ψ P m m' Θ Θ' L _ hP D S S' l l' N' fN' gN' hi g
  let _ := ft F K
  have := fiU (P := P) fN' (InertiaOfLevel N P) inf_le_left
  have li : ∀ t u, lam ψ⁻¹ t u = (lam ψ t u)⁻¹ := fun _ _ => p0_inv _
  let ι := Gal F ⧸ (Gal K).subgroupOf (Gal F)
  symm
  refine (cosetSum_character_combination (U := InertiaOfLevel N P) (U' := InertiaOfLevel N' P) (ι := ι × ι)
    (fun i => tm (Θ * cS K ψ) P g i.1.out * tm (Θ' * cS K ψ⁻¹) P g i.2.out) (fun i u => lam ψ i.1.out u * (lam ψ i.2.out u)⁻¹)
    (fun i => (lam_mu L i.1.out.2).mul (lam_mu L i.2.out.2).inv)
    (fun u => (IndS F K (Θ * cS K ψ) P * IndS F K (Θ' * cS K ψ⁻¹) P) (g * u)) (fun u hu => ?_)
    fun u hu v hv => by rw [← mul_assoc, hi v hv]).trans ?_
  · rw [Pi.mul_apply, ind_u L hP l le_rfl hu, ind_u L hP l' le_rfl hu, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [li, mul_mul_mul_comm]; rfl
  congr 1
  simp only [deep_iff L D (Subtype.prop _) (Subtype.prop _)]
  rw [Fintype.sum_prod_type_right, ind_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (pick (fun a => tm (Θ * cS K ψ) P g a * tm (Θ' * cS K ψ⁻¹) P g j.out) (fun _ _ => Iff.rfl) j.out.2 fun a k => by
    simp only [(Eqv.mul S.2.2 cS_eqv).tm k]).trans ?_
  simp only [tm, Pi.mul_apply]
  by_cases hg : (j.out : G)⁻¹ * g * j.out ∈ WW K ((j.out : G)⁻¹ • P)
  · rw [mul_mul_mul_comm, cS_cc (mx hP _) hg, mul_one]
  · simp [characterSystem_eq_zero_of_notMem S (mx hP _) hg]
end SolubleTowers.DeepCharacterCliffordTheory
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemCompactness
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
theorem eq_algebraMap_of_norm_pow_eq {F L : Type} [Field F] [Field L] [Algebra F L] [CharZero F] [FiniteDimensional F L] {n q : ℕ} (n0 : 0 < n)
    (q0 : 0 < q) (a : F) (β : L) (h : ∀ k : ℕ, Algebra.norm F (((1 + q * k : ℕ) : L) + β) ^ n =
      Algebra.norm F (((1 + q * k : ℕ) : L) + algebraMap F L a) ^ n) : β = algebraMap F L a := by
  let Ω := AlgebraicClosure L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  let A : L → Polynomial Ω := fun b => (∏ σ : L →ₐ[F] Ω, (X + C (σ b))) ^ n
  have ev : ∀ b (m : ℕ), (A b).eval (m : Ω) = algebraMap F Ω (Algebra.norm F ((m : L) + b) ^ n) := fun b m => by
    rw [map_pow, Algebra.norm_eq_prod_embeddings]
    simp [A, eval_prod]
  have e : A β = A (algebraMap F L a) := eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ((1 + q * k : ℕ) : Ω)) (fun i j e => by
      have := Nat.cast_injective (R := Ω) e
      exact Nat.eq_of_mul_eq_mul_left q0 (by omega)) fun k => by
      show _ = _
      rw [ev, ev, h])
  let σ₀ : L →ₐ[F] Ω := IsScalarTower.toAlgHom F L Ω
  have := congrArg (eval (-σ₀ β)) e
  simp only [A, eval_pow, eval_prod, eval_add, eval_X, eval_C] at this
  rw [Finset.prod_eq_zero (Finset.mem_univ σ₀) (neg_add_cancel _), zero_pow n0.ne', eq_comm,
    pow_eq_zero_iff n0.ne', Finset.prod_eq_zero_iff] at this
  obtain ⟨σ, -, hσ⟩ := this
  refine σ₀.injective ?_
  rw [AlgHom.commutes] at hσ
  exact (neg_add_eq_zero.1 hσ).trans (σ₀.commutes a).symm
theorem unit (y : Pt) (z : 𝓞 y.k) : ∃ w : y.W, (w : G) ∈ LocalInertiaGroup y.k y.P ∧
    (weilReciprocityMap y w : y.K) = algebraMap y.k y.K (1 + (Ideal.absNorm y.v.asIdeal : y.k) * z) := by
  have hv : Valued.v (algebraMap y.k y.K (1 + (Ideal.absNorm y.v.asIdeal : y.k) * z)) = 1 := by
    refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' y.v _).trans ?_
    have := (y.v.valuation_lt_one_iff_mem (K := y.k) _).2
      (y.v.asIdeal.mul_mem_right z (Ideal.absNorm_mem y.v.asIdeal))
    refine Valuation.map_one_add_of_lt _ ?_
    simpa using this
  obtain ⟨w, hw⟩ := LocalCoefficients.wlf.rc.surj y (Units.mk0 _ ((Valuation.ne_zero_iff _).1 (hv.trans_ne one_ne_zero)))
  refine ⟨w, LocalCoefficients.Lift.mem_inertia_of_norm_recL_eq_one y ?_, congrArg Units.val hw⟩
  have := SymplecticTransfer.norm_of_val _ (hv.trans WithZero.exp_zero.symm)
  rw [hw]
  simpa using this
theorem q1 (y : Pt) : 1 < Ideal.absNorm y.v.asIdeal := by
  have := weil.phi y
  exact this.2.2.2 ▸ this.2.2.1
theorem finiteDimensional_of_isExt {x y : Pt} (l : x.IsLocalExtension y) {f : x.K →+* y.K} (hf : x.IsExt y f) :
    letI := f.toAlgebra; FiniteDimensional x.K y.K := by
  let _ := f.toAlgebra
  refine FiniteDimensional.of_finrank_pos ?_
  rw [locDeg l hf]
  refine Nat.pos_of_ne_zero fun e => ?_
  have h1 := (relfinrank_eq l.1 (L := y.k))
  rw [h1.1] at h1
  have := Subgroup.relIndex_inter_ne_zero h1.2 (Dec x.P)
  refine this ?_
  rw [inf_comm, inf_comm (Gal x.k)]
  simpa only [Pt.D, AutomorphyLiftingStatement.loc, ← l.2] using e
theorem exists_inertia_reciprocity_pow_ne_one {x y : Pt} (l : x.IsLocalExtension y) {n : ℕ} (n0 : 0 < n) :
    ∃ w : x.W, (w : G) ∈ LocalInertiaGroup y.k y.P ∧ weilReciprocityMap x w ^ n ≠ 1 := by
  obtain ⟨w, h1, h2⟩ := unit y 1
  have wx : (w : G) ∈ x.W := ((weil.sub x y l).1.le w.2).1
  refine ⟨⟨w, wx⟩, h1, fun e => ?_⟩
  obtain ⟨f, hf, -⟩ := F.ext x y l
  let _ := f.toAlgebra
  have := finiteDimensional_of_isExt l hf
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
  have m := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x y l ⟨w, wx⟩ w rfl
  rw [localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf), h2, show algebraMap y.k y.K (1 + (Ideal.absNorm y.v.asIdeal : y.k) * (1 : 𝓞 y.k)) =
    algebraMap x.K y.K ((1 + Ideal.absNorm y.v.asIdeal : ℕ) : x.K) by simp, Algebra.norm_algebraMap] at m
  have e' := congrArg Units.val e
  rw [Units.val_pow_eq_pow_val, m, ← pow_mul, Units.val_one] at e'
  have e2 : (1 + Ideal.absNorm y.v.asIdeal) ^ (Module.finrank x.K y.K * n) = 1 := by exact_mod_cast e'
  have := q1 y
  have d : 0 < Module.finrank x.K y.K := Module.finrank_pos
  rcases Nat.pow_eq_one.1 e2 with h | h
  · omega
  · exact (mul_pos d n0).ne' h
theorem exists_conj_reciprocity_pow_ne {x y : Pt} (l : x.IsLocalExtension y) {n : ℕ} (n0 : 0 < n) {s : G} (hs : s ∉ Gal x.k) (hP : y.P = s • y.P)
    {σ : y.k ≃+* y.k} (hσ : ∀ a, (σ a : Qb) = s a) :
    ∃ w w' : x.W, (w : G) ∈ LocalInertiaGroup y.k y.P ∧ (w' : G) = s * w * s⁻¹ ∧ weilReciprocityMap x w ^ n ≠ weilReciprocityMap x w' ^ n := by
  by_contra H
  push Not at H
  obtain ⟨c, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := y) (x' := y) (σ := σ) hσ hP
  obtain ⟨f, hf, -⟩ := F.ext x y l
  let _ := f.toAlgebra
  have := finiteDimensional_of_isExt l hf
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
  have wx : ∀ w : y.W, (w : G) ∈ x.W := fun w => ((weil.sub x y l).1.le w.2).1
  have hq := q1 y
  set q := Ideal.absNorm y.v.asIdeal
  have key : ∀ a : 𝓞 x.k, s (a : x.k) = (a : x.k) := fun a => by
    let a' : 𝓞 y.k := RingOfIntegers.mapRingHom (F.inc l.1) a
    have fa : algebraMap x.K y.K (algebraMap x.k x.K (q * a)) = algebraMap y.k y.K (q * a') :=
      hf.2 _ _ (by simp; left; rfl)
    have := eq_algebraMap_of_norm_pow_eq n0 (by omega : 0 < q) (algebraMap x.k x.K (q * a)) (c (algebraMap y.k y.K (q * a'))) fun k => by
      obtain ⟨w, h1, h2⟩ := unit y (k + a')
      obtain ⟨w', e1, e2⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity w
      have e := congrArg Units.val (H ⟨w, wx w⟩ ⟨w', wx w'⟩ h1 e1)
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x y l _ w rfl,
        rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x y l _ w' rfl, localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf), localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf), e2] at e
      have h3 : (weilReciprocityMap y w : y.K) = ((1 + q * k : ℕ) : y.K) + algebraMap y.k y.K (q * a') := by
        rw [h2]; simp [mul_add, add_assoc, q]
      have h4 : (WeilDeligneTheory.A.un c.toRingHom (weilReciprocityMap y w) : y.K) = ((1 + q * k : ℕ) : y.K) + c (algebraMap y.k y.K (q * a')) := by
        show c (weilReciprocityMap y w : y.K) = _
        rw [h3, map_add, map_natCast]
      rw [h3, h4, ← fa] at e
      rw [← fa]; exact e.symm
    rw [fa] at this
    have h5 := (algebraMap y.k y.K).injective ((t.ex.2 _).symm.trans this)
    have h6 : σ a' = a' := by
      have : (q : y.k) * σ a' = q * a' := by simpa using h5
      exact mul_left_cancel₀ (by exact_mod_cast (by omega : q ≠ 0)) this
    have := hσ a'
    rw [h6] at this
    exact this.symm
  refine hs (mem_Gal.2 fun a ha => ?_)
  obtain ⟨b, d, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 x.k) (⟨a, ha⟩ : x.k)
  have e' : ((b : x.k) : Qb) / ((d : x.k) : Qb) = a := congrArg Subtype.val e
  rw [← e', map_div₀, key, key]
end SolubleTowers.SystemCompactness
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemCompactness
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open ClassFieldsTheory.D (th th_mem th_conj)
theorem glob (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) (K : Fld) [NumberField K] (P hP P' hP') (a : (PolarisedDeformation.pt K P hP).Kˣ) (ha : a ≠ 1) :
    ∃ (ψ : Gal K →* ℂˣ) (ξ : (PolarisedDeformation.pt K P hP).Kˣ →* ℂˣ), HasFiniteLevel₅ ψ ∧ ξ a ≠ 1 ∧
      (∀ w : (PolarisedDeformation.pt K P hP).W, th ψ w = ξ (weilReciprocityMap _ w)) ∧
      ((PolarisedDeformation.pt K P' hP').v ≠ (PolarisedDeformation.pt K P hP).v → ∀ g ∈ WW K P', th ψ g = 1) := by
  obtain ⟨ξ, c, ⟨n, n0, hn⟩, h1⟩ := AutomorphicTensorProduct.InducedTypeExistence.ex_sep (x := ptV K (PolarisedDeformation.pt K P hP).v) ha
  have fo : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun a => by simpa using hn a⟩
  obtain ⟨η, e0, -, e⟩ := hX K {(PolarisedDeformation.pt K P hP).v, (PolarisedDeformation.pt K P' hP').v}
    (Function.update (fun _ => 1) (PolarisedDeformation.pt K P hP).v ξ) fun w _ => by
      by_cases h : w = (PolarisedDeformation.pt K P hP).v
      · subst h; rw [Function.update_self]; exact ⟨c, fo⟩
      · rw [Function.update_of_ne h]; exact ⟨continuous_const, IsOfFinOrder.one⟩
  obtain ⟨ψ, f, ar⟩ := (hA K).2.1 η e0.1
  have k := ((hA K).2.2 ψ η f ar).2
  refine ⟨ψ, ξ, f, h1, fun w => ?_, fun h g hg => ?_⟩
  · have := e (PolarisedDeformation.pt K P hP).v (by simp)
    rw [Function.update_self] at this
    rw [th_mem ψ (ClassFieldsTheory.D.weilGroup_le_galoisGroup₂ _ w.2), k P hP _ w rfl, ← this]; rfl
  · have := e (PolarisedDeformation.pt K P' hP').v (by simp)
    rw [Function.update_of_ne h] at this
    rw [th_mem ψ (ClassFieldsTheory.D.weilGroup_le_galoisGroup₂ (PolarisedDeformation.pt K P' hP') hg), k P' hP' _ ⟨g, hg⟩ rfl]
    exact congrArg Units.val (DFunLike.congr_fun this _)
theorem core (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) {F K N : Fld} [NumberField K] (h : F ≤ K) (L : SolubleTowers.N.Lvl F K N) {P : Ideal Zb} (hP : P.IsMaximal)
    {s : G} (sF : s ∈ Gal F) (sK : s ∉ Gal K) {n : ℕ} (n0 : 0 < n) :
    ∃ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ ∧ ∃ u ∈ Ine P ⊓ Gal N, th ψ u ^ n ≠ th ψ (s * u * s⁻¹) ^ n := by
  let x := PolarisedDeformation.pt K P hP
  let y := ptP N L.1 P hP
  have l : x.IsLocalExtension y := ⟨L.2.2, rfl⟩
  have hP' := WeilDeligneTheory.A.max_smul hP s
  by_cases hv : (PolarisedDeformation.pt K _ hP').v = x.v
  · obtain ⟨m1, m2⟩ := weil.mv (PolarisedDeformation.pt K _ hP') x le_rfl (hv ▸ x.ov)
    generalize mv (PolarisedDeformation.pt K _ hP') x = a at m1 m2
    change a ∈ Gal K at m1
    have aF : a * s ∈ Gal F := mul_mem (Gal_anti h m1) sF
    obtain ⟨σ, hσ⟩ := LocalLanglandsCorrespondence.fx.ex_sig (K := N) (L.2.1.2 _ aF) (fun t ht => by simpa using L.2.1.2 _ (inv_mem aF) t ht)
    obtain ⟨w, w', h1, h2, h3⟩ := exists_conj_reciprocity_pow_ne l n0 (s := a * s) (fun e => sK ((mul_mem_cancel_left m1).1 e))
      (m2.trans (mul_smul a s P).symm) hσ
    obtain ⟨ψ, ξ, f, e1, e2, -⟩ := glob hX hA K P hP P hP _ (div_ne_one.2 h3)
    refine ⟨ψ, f, w, h1, fun e => e1 ?_⟩
    rw [show s * w * s⁻¹ = a⁻¹ * w' * a by rw [h2]; group, th_conj ψ m1, e2, e2] at e
    rw [map_div, map_pow, map_pow, div_eq_one]
    exact Units.ext (by simpa using e)
  · obtain ⟨w, h1, h2⟩ := exists_inertia_reciprocity_pow_ne_one l n0
    obtain ⟨ψ, ξ, f, e1, e2, e3⟩ := glob hX hA K P hP _ hP' _ h2
    refine ⟨ψ, f, w, h1, fun e => e1 ?_⟩
    rw [e2, e3 hv _ ((weil.le (PolarisedDeformation.pt K _ hP')).1 ⟨mem_Ine_smul.2 (show s⁻¹ * (s * w * s⁻¹) * s ∈ Ine P by
      rw [show s⁻¹ * (s * w * s⁻¹) * s = w by group]; exact h1.1),
      Gal_anti L.2.2 (L.2.1.2 _ sF _ h1.2)⟩), one_pow] at e
    rw [map_pow]
    exact Units.ext (by simpa using e)
def FiniteLevelCharacterGroup (K : Fld) : Subgroup (Gal K →* ℂˣ) where
  carrier := {ψ | HasFiniteLevel₅ ψ}
  one_mem' := ⟨⊥, inferInstance, fun _ _ => rfl⟩
  mul_mem' h h' := ClassFieldsTheory.D.HasFiniteLevel₄.mul h h'
  inv_mem' h := ClassFieldsTheory.D.HasFiniteLevel₄.inv h
def NonSeparatingCharacters (K : Fld) (U : Subgroup G) (t t' : G) : Subgroup (FiniteLevelCharacterGroup K) where
  carrier := {ψ | ∀ u ∈ U, ∀ a b : Gal K, (a : G) = t⁻¹ * u * t → (b : G) = t'⁻¹ * u * t' → ψ.1 a = ψ.1 b}
  one_mem' _ _ _ _ _ _ := rfl
  mul_mem' {a b} h h' u hu c d e e' := by
    simp only [Subgroup.coe_mul, MonoidHom.mul_apply, h u hu c d e e', h' u hu c d e e']
  inv_mem' {a} h u hu c d e e' := by
    simp only [Subgroup.coe_inv, MonoidHom.inv_apply, h u hu c d e e']
end SolubleTowers.SystemCompactness
namespace SolubleTowers.N
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction SystemCompactness
open ClassFieldsTheory.D (th th_mem th_conj)
theorem deepEx (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) : DeepEx := fun F K _ _ h N T L hT => by
  have cj : ∀ t ∈ Gal F, ∀ u ∈ Gal N, t⁻¹ * u * t ∈ Gal K := fun t ht u hu =>
    Gal_anti L.2.2 (by simpa using L.2.1.2 _ (inv_mem ht) u hu)
  let Q := Gal F ⧸ (Gal K).subgroupOf (Gal F)
  have : ((Gal K).subgroupOf (Gal F)).FiniteIndex := ⟨fun e => (relfinrank_eq h).2 ((relfinrank_eq h).1.trans e)⟩
  let _ : Fintype Q := Fintype.ofFinite _
  let S : Finset (Ideal Zb × Q × Q) := T ×ˢ (Finset.univ.filter fun q => q.1 ≠ q.2)
  let B : Ideal Zb × Q × Q → Subgroup (FiniteLevelCharacterGroup K) := fun i => NonSeparatingCharacters K (Ine i.1 ⊓ Gal N) i.2.1.out i.2.2.out
  by_contra H
  push Not at H
  have hc : ⋃ i ∈ S, (1 : FiniteLevelCharacterGroup K) • (B i : Set (FiniteLevelCharacterGroup K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun ψ => ?_
    obtain ⟨P, hP, d⟩ := H ψ.1 ψ.2
    unfold Deep at d
    push Not at d
    obtain ⟨t, ht, t', ht', n, d⟩ := d
    simp only [Set.mem_iUnion, one_smul]
    refine ⟨(P, ((⟨t, ht⟩ : Gal F) : Q), ((⟨t', ht'⟩ : Gal F) : Q)), Finset.mem_product.2 ⟨hP, Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun e => n (QuotientGroup.eq (s := (Gal K).subgroupOf (Gal F)) (a := ⟨t, ht⟩) (b := ⟨t', ht'⟩) |>.1 e)⟩⟩, fun u hu a b ea eb => Units.ext ?_⟩
    obtain ⟨c, ec⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal F)) ⟨t, ht⟩
    obtain ⟨c', ec'⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal F)) ⟨t', ht'⟩
    simp only at ea eb
    rw [ec] at ea
    rw [ec'] at eb
    rw [← th_mem ψ.1 a.2, ← th_mem ψ.1 b.2, ea, eb]
    have k := d u hu
    have k1 := th_conj ψ.1 (u := c.1.1) c.2 (t⁻¹ * u * t)
    have k2 := th_conj ψ.1 (u := c'.1.1) c'.2 (t'⁻¹ * u * t')
    refine Eq.trans ?_ (k1.trans (k.trans (k2.symm.trans ?_))) <;> simp [mul_assoc]
  obtain ⟨⟨P, q, q'⟩, hi, hf⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := B) (g := fun _ => 1) hc
  obtain ⟨hP, hq⟩ := Finset.mem_product.1 hi
  have hq := (Finset.mem_filter.1 hq).2
  obtain ⟨ψ, f, u, hu, e⟩ := core hX hA h L (WeilDeligneTheory.A.max_smul (hT P hP) (q.out : G)⁻¹)
    (s := (q'.out : G)⁻¹ * q.out) (mul_mem (inv_mem q'.out.2) q.out.2)
    (fun e => hq (q.out_eq'.symm.trans (((QuotientGroup.eq (s := (Gal K).subgroupOf (Gal F)) (a := q'.out) (b := q.out)).2
      e).symm.trans q'.out_eq'))) (Nat.pos_of_ne_zero hf.index_ne_zero)
  have hN := L.2.1.2 _ q.out.2 _ hu.2
  have m1 := cj _ q.out.2 _ hN
  have m2 := cj _ q'.out.2 _ hN
  have := Subgroup.pow_index_mem (B (P, q, q')) ⟨ψ, f⟩ _ ⟨by simpa using mem_Ine_smul.1 hu.1, hN⟩ ⟨_, m1⟩ ⟨_, m2⟩ rfl rfl
  have := congrArg Units.val this
  simp only [Subgroup.coe_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← th_mem ψ m1, ← th_mem ψ m2] at this
  refine e ?_
  simpa [mul_assoc] using this
end SolubleTowers.N
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.WeilGroupMonotonicity
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL LocalLanglandsCorrespondence
open SolubleTowers.N (PrimeIndexedFunctionSystem IndS CharacterSystemRestriction cS IsCharacterSystem)
variable {k K : Fld} [NumberField k] [NumberField K]

theorem inducedSystem_apply (F K : Fld) (Θ : PrimeIndexedFunctionSystem) (P : Ideal Zb) (g : G) : IndS F K Θ P g = LocalLanglandsCorrespondence.mr.ind (Gal F) (Gal K) Θ P g := rfl

lemma ind_eq' {x y : Pt} {s : G} (h : WeilDeligneTheory.Ov x y s) {T : Type} [Fintype T] {r : T → G} (hr : Reps (WW x.k y.P) y.W r)
    {n : ℕ} {θ : G → ℂ} (hθ : IC y n θ) (g : G) : restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ) g =
      ∑ τ, θ ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) := by
  by_cases hg : g ∈ x.W
  · rw [restrictConjCharacter_of_mem hg, induceCharacter_eq_sum hr _ (fun u _ hu g => ClassFieldsTheory.X.cls hθ hu g)
      ((h.memW WeilDeligneTheory.weil).2 (by simpa [mul_assoc] using hg))]
    simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem hg, Finset.sum_eq_zero fun τ _ => ?_]
    refine (isWeilCharacter_iff.1 hθ).not_mem ?_
    intro e
    apply hg
    have := (h.memW WeilDeligneTheory.weil).1 (mul_mem (mul_mem (hr.mem τ) (h.leW WeilDeligneTheory.weil e)) (inv_mem (hr.mem τ)))
    simpa [mul_assoc] using this

lemma exists_s (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (w : AutomorphicTensorProduct.Pl K) :
    ∃ s : G, w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v → s ∈ Gal k ∧ (s • P).under (𝓞 K) = w.asIdeal := by
  by_cases hw : w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v
  swap; · exact ⟨1, fun h => (hw h).elim⟩
  have hu := BaseChangeAndInduction.mem_placesOver₆.1 hw
  have hQ : (WeilDeligneTheory.ptV K w).P.IsMaximal := (WeilDeligneTheory.ptV K w).max
  have e2 := PolarisedDeformation.ka.under_place_point h _ hQ
  rw [PolarisedDeformation.ka.place_point_of_place, hu] at e2
  have e3 : P.under (𝓞 k) = (WeilDeligneTheory.ptV K w).P.under (𝓞 k) := congrArg (·.asIdeal) e2
  have := hP.isPrime; have := hQ.isPrime
  obtain ⟨s, hs, e⟩ := trans_primes k P _ e3
  exact ⟨s, fun _ => ⟨hs, by rw [← e]; exact (WeilDeligneTheory.ptV K w).ov⟩⟩

theorem decomp_of (h : k ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hS : IsCharacterSystem K m Θ) (P : Ideal Zb) (hP : P.IsMaximal) (s : AutomorphicTensorProduct.Pl K → G)
    (hs : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ (s w • P).under (𝓞 K) = w.asIdeal) :
    IndS k K Θ P = ∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v,
      restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW K (s w • P)) (Θ (s w • P))) := by
  generalize hV : BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v = V at hs ⊢
  have hW := WeilDeligneTheory.weil
  have hm : ∀ w : V, (s w • P).IsMaximal := fun w => WeilDeligneTheory.max_smul _ hP
  have o : ∀ w : V, WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K (s w • P) (hm w)) (s w) := fun w => ⟨h, (hs w w.2).1, rfl⟩
  choose T fT ρ hρ using fun w => (o w).reps hW
  have hD : ∀ (w : V) τ, ρ w τ • (s w • P) = s w • P := fun w τ =>
    mem_Dec.1 (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k (s w • P) (hm w))).2 ((hρ w).mem τ))).1
  have eP : ∀ (w : V) τ, ((s w)⁻¹ * ρ w τ)⁻¹ • P = s w • P := fun w τ => by
    rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff, hD]
  have H' : Reps (Gal k) (Gal K) fun p : Σ w : V, T w => (s p.1)⁻¹ * ρ p.1 p.2 := by
    refine ⟨fun p => (Gal k).mul_mem (inv_mem (hs p.1 p.1.2).1)
      (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k _ (hm p.1))).2 ((hρ p.1).mem p.2))).2, fun γ hγ => ?_, ?_⟩
    · have hQ' : (γ⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
      have hw0 : (PolarisedDeformation.pt K (γ⁻¹ • P) hQ').v ∈ V := hV ▸ BaseChangeAndInduction.mem_placesOver₆.2 (by
        rw [PolarisedDeformation.ka.under_place_point h _ hQ']
        exact IsDedekindDomain.HeightOneSpectrum.ext (LocalLanglandsCorrespondence.ml.under_smul (inv_mem hγ)))
      let w : V := ⟨_, hw0⟩
      have e1 : (s w • P).under (𝓞 K) = (γ⁻¹ • P).under (𝓞 K) := (hs w hw0).2
      have := (hm w).isPrime; have := hQ'.isPrime
      obtain ⟨u, hu, e⟩ := trans_primes K _ _ e1
      have hd : s w * γ * u ∈ (PolarisedDeformation.pt k (s w • P) (hm w)).D := Subgroup.mem_inf.2
        ⟨mem_Dec.2 (show (s w * γ * u) • (s w • P) = s w • P by rw [mul_smul, mul_smul, ← e, smul_inv_smul]),
          (Gal k).mul_mem ((Gal k).mul_mem (hs w hw0).1 hγ) (Gal_anti h hu)⟩
      obtain ⟨ω, h1, h2⟩ := hW.dense _ K inferInstance _ hd
      obtain ⟨τ, hτ⟩ := (hρ w).ex ω h1
      refine ⟨⟨w, τ⟩, ?_⟩
      have hyW : (ρ w τ)⁻¹ * ω ∈ Gal K := (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt K _ (hm w))).2 hτ)).2
      have := (Gal K).mul_mem ((Gal K).mul_mem hyW h2) (inv_mem hu)
      simpa [mul_assoc] using this
    · rintro ⟨w, τ⟩ ⟨w', τ'⟩ hx
      have e : s w' • P = (((s w)⁻¹ * ρ w τ)⁻¹ * ((s w')⁻¹ * ρ w' τ'))⁻¹ • (s w • P) := by
        rw [← eP w τ, ← mul_smul, ← eP w' τ']
        congr 1
        group
      have hww : (w : AutomorphicTensorProduct.Pl K) = w' := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [← (hs w w.2).2, ← (hs w' w'.2).2, e, LocalLanglandsCorrespondence.ml.under_smul (inv_mem hx)]
      obtain rfl : w = w' := Subtype.ext hww
      obtain rfl := (hρ w).inj τ τ' (by
        rw [(o w).eqW hW]
        refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hρ w).mem τ)) ((hρ w).mem τ'), ?_⟩
        show _ ∈ Gal K
        simpa [mul_assoc] using hx)
      rfl
  funext g
  obtain ⟨e, -⟩ := H'.equiv (reps_out (Gal k) (Gal K))
  have := Fintype.ofEquiv _ e
  rw [IndS, finsum_eq_sum_of_fintype, Finset.sum_apply, ← Finset.sum_coe_sort V]
  refine ((reps_out (Gal k) (Gal K)).sum_eq H' (fun u => Θ (u⁻¹ • P) (u⁻¹ * g * u))
    (fun a _ u _ hu => ?_)).trans ?_
  · have := hS.2.2 u⁻¹ (inv_mem hu) (a⁻¹ • P) (a⁻¹ * g * a)
    simp only [mul_inv_rev, mul_smul, inv_inv, mul_assoc] at this ⊢
    exact this
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) (ind_eq' (o w) (hρ w) (hS.1 _ (hm w)) g).symm
  show Θ (((s w)⁻¹ * ρ w τ)⁻¹ • P) _ = _
  rw [eP w τ]

lemma isLocalCharacter_induction_term (A : GaloisWeilCharacterProperties) (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal k) {n : ℕ} {θ : G → ℂ}
    (h1 : IC (PolarisedDeformation.pt K (s • P) (WeilDeligneTheory.max_smul s hP)) n θ) :
    ∃ m, IC (PolarisedDeformation.pt k P hP) m (restrictConjCharacter (PolarisedDeformation.pt k P hP).W s⁻¹ (induceCharacter (WW k (s • P)) (WW K (s • P)) θ)) := by
  have hQ : (s • P).IsMaximal := WeilDeligneTheory.max_smul s hP
  have o : WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K (s • P) hQ) s := ⟨h, hs, rfl⟩
  obtain ⟨ρ, r1, r2⟩ := ClassFieldsTheory.X.isCh_relIndex_mul_indC (x := PolarisedDeformation.pt k (s • P) hQ) (y := PolarisedDeformation.pt K (s • P) hQ) ⟨h, rfl⟩ h1
  exact ⟨_, (o.back WeilDeligneTheory.weil (b := False) ⟨ρ, r1, fun h => h.elim, r2⟩).isWeilCharacter₂⟩

lemma ind_one (A : GaloisWeilCharacterProperties) (h : k ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hS : IsCharacterSystem K m Θ) (P : Ideal Zb) (hP : P.IsMaximal) :
    IndS k K Θ P 1 = (m * k.relfinrank K : ℕ) := by
  rw [IndS]
  have h1 : ∀ t : Gal k ⧸ (Gal K).subgroupOf (Gal k),
      Θ ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * 1 * (t.out : G)) = m := fun t => by
    rw [mul_one, inv_mul_cancel]
    exact ((A _ m 0 _ 0).1 (hS.1 _ (WeilDeligneTheory.max_smul _ hP))).1
  obtain ⟨e1, e2⟩ := relfinrank_eq h
  have : ((Gal K).subgroupOf (Gal k)).FiniteIndex := ⟨by rw [← Subgroup.relIndex, ← e1]; exact e2⟩
  have := Fintype.ofFinite (Gal k ⧸ (Gal K).subgroupOf (Gal k))
  rw [finsum_congr h1, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, e1, Subgroup.relIndex,
    Subgroup.index, Nat.card_eq_fintype_card]
  simp [mul_comm]

theorem isLocalCharacter_inducedSystem (A : GaloisWeilCharacterProperties) (h : k ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hS : IsCharacterSystem K m Θ) (P : Ideal Zb) (hP : P.IsMaximal) :
    IC (PolarisedDeformation.pt k P hP) (m * k.relfinrank K) (IndS k K Θ P) := by
  choose s hs using exists_s h P hP
  obtain ⟨n, hn⟩ : ∃ n, IC (PolarisedDeformation.pt k P hP) n (IndS k K Θ P) := by
    rw [decomp_of h hS P hP s hs]
    exact LocalLanglandsCorrespondence.ml.isCharacter_sum₂ A _ _ _ fun w hw => isLocalCharacter_induction_term A h P hP (hs w hw).1 (hS.1 _ _)
  have h1 := ((A _ n 0 _ 0).1 hn).1
  rw [ind_one A h hS P hP] at h1
  rwa [Nat.cast_injective h1]
end SolubleTowers.WeilGroupMonotonicity
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.WeilGroupMonotonicity
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL LocalLanglandsCorrespondence LocalLanglandsCorrespondence.mr
open SolubleTowers.N (PrimeIndexedFunctionSystem IndS CharacterSystemRestriction cS IsCharacterSystem Lvl LevAt)
variable {F K K' : Fld} [NumberField F] [NumberField K] [NumberField K'] {m m' : ℕ} {Θ Θ' : PrimeIndexedFunctionSystem} {P : Ideal Zb} {g : G}

lemma nm_smul {s : G} (hP : ¬ P.IsMaximal) : ¬ (s • P).IsMaximal := fun h => hP (by simpa using WeilDeligneTheory.max_smul s⁻¹ h)
lemma cj (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal K) (g : G) : s * g * s⁻¹ ∈ WW K (s • P) ↔ g ∈ WW K P := by
  have c := (WeilDeligneTheory.weil.conj (PolarisedDeformation.pt K P hP) s (s * g * s⁻¹) hs).1
  rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group] at c
  exact c
lemma conjRestriction_zero (H : Subgroup G) (s : G) : restrictConjCharacter H s 0 = 0 := funext fun g => by
  by_cases hg : g ∈ H
  · rw [restrictConjCharacter_of_mem hg]; rfl
  · rw [restrictConjCharacter_of_not_mem hg]; rfl
lemma supp (hS : IsCharacterSystem K m Θ) (hg : g ∉ WW K P) : Θ P g = 0 := by
  by_cases hP : P.IsMaximal
  · exact (isWeilCharacter_iff.1 (hS.1 P hP)).not_mem hg
  · rw [hS.2.1 P hP]; rfl
lemma inducedSystem_eq_zero_of_not_isMaximal (hS : IsCharacterSystem K m Θ) (hP : ¬ P.IsMaximal) : IndS F K Θ P = 0 := funext fun g => by
  rw [IndS]
  refine (finsum_congr fun t => ?_).trans finsum_zero
  rw [hS.2.1 _ (nm_smul hP)]; rfl
theorem isCharacterSystem_ind₂ (A : GaloisWeilCharacterProperties) (h : F ≤ K) (hS : IsCharacterSystem K m Θ) : IsCharacterSystem F (m * F.relfinrank K) (IndS F K Θ) :=
  ⟨fun P hP => isLocalCharacter_inducedSystem A h hS P hP, fun P hP => inducedSystem_eq_zero_of_not_isMaximal hS hP, fun s hs P g => ind_eqv (H₀ := Gal K) hS.2.2 s hs P g⟩
theorem proj (hS : IsCharacterSystem K m Θ) (hS' : IsCharacterSystem F m' Θ') : IndS F K (Θ * CharacterSystemRestriction K Θ') = IndS F K Θ * Θ' := by
  funext P g
  haveI := fin_q (Gal F) (Gal K)
  show ind (Gal F) (Gal K) _ P g = ind (Gal F) (Gal K) Θ P g * Θ' P g
  rw [ind_mul (Φ := Θ') fun r hr => by
    have := hS'.2.2 r⁻¹ (inv_mem hr) P g; rwa [inv_inv] at this]
  congr 1; funext Q x
  show Θ Q x * restrictConjCharacter (WW K Q) 1 (Θ' Q) x = _
  by_cases hx : x ∈ WW K Q
  · rw [restrictConjCharacter_of_mem hx]; simp
  · rw [supp hS hx]; simp
theorem isCharacterSystem_add (A : GaloisWeilCharacterProperties) (hS : IsCharacterSystem K m Θ) (hS' : IsCharacterSystem K m' Θ') : IsCharacterSystem K (m + m') (Θ + Θ') := by
  refine ⟨fun P hP => (((A _ m m' _ _).1 (hS.1 P hP)).2.2.2.2.1 (hS'.1 P hP)).1, fun P hP => ?_, fun s hs P g => ?_⟩
  · simp [hS.2.1 P hP, hS'.2.1 P hP]
  · simp [hS.2.2 s hs P g, hS'.2.2 s hs P g]
theorem isCharacterSystem_mul₂ (A : GaloisWeilCharacterProperties) (hS : IsCharacterSystem K m Θ) (hS' : IsCharacterSystem K m' Θ') : IsCharacterSystem K (m * m') (Θ * Θ') := by
  refine ⟨fun P hP => (((A _ m m' _ _).1 (hS.1 P hP)).2.2.2.2.1 (hS'.1 P hP)).2.1, fun P hP => ?_, fun s hs P g => ?_⟩
  · simp [hS.2.1 P hP]
  · simp [hS.2.2 s hs P g, hS'.2.2 s hs P g]
theorem ind_add' : IndS F K (Θ + Θ') = IndS F K Θ + IndS F K Θ' := by
  funext P g
  haveI := fin_q (Gal F) (Gal K)
  exact ind_add (H := Gal F) (H₀ := Gal K) Θ Θ'
theorem isCharacterSystem_res (A : GaloisWeilCharacterProperties) (h : F ≤ K) (hS : IsCharacterSystem F m Θ) : IsCharacterSystem K m (CharacterSystemRestriction K Θ) := by
  refine ⟨fun P hP => ((A (PolarisedDeformation.pt F P hP) m 0 _ 0).2.2.2.2.2.2.2 (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩).1 (hS.1 P hP),
    fun P hP => ?_, fun s hs P g => ?_⟩
  · show restrictConjCharacter _ _ (Θ P) = 0
    rw [hS.2.1 P hP, conjRestriction_zero]
  by_cases hP : P.IsMaximal
  · have c := cj hP hs g
    show restrictConjCharacter (WW K (s • P)) 1 (Θ (s • P)) _ = restrictConjCharacter (WW K P) 1 (Θ P) g
    by_cases hg : g ∈ WW K P
    · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (c.2 hg)]
      simpa using hS.2.2 s (Gal_anti h hs) P g
    · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem (mt c.1 hg)]
  · show restrictConjCharacter (WW K (s • P)) 1 (Θ (s • P)) _ = restrictConjCharacter (WW K P) 1 (Θ P) g
    rw [hS.2.1 P hP, hS.2.1 _ (nm_smul hP)]; simp only [conjRestriction_zero]; rfl
theorem isCharacterSystem_cS (ψ : Gal K →* ℂˣ) (hψ : SolubleTowers.HasFiniteLevel₅ ψ) : IsCharacterSystem K 1 (cS K ψ) := by
  have hle : ∀ Q : Ideal Zb, WW K Q ≤ Gal K := fun Q => (Subgroup.closure_le _).2 fun _ h => h.1
  refine ⟨fun P hP => ?_, fun P hP => if_neg hP, fun s hs P g => ?_⟩
  · obtain ⟨N, fN, hN⟩ := hψ
    let ρ : WW K P →* Mat 1 ℂ := ((Matrix.scalar (Fin 1) : ℂ →+* Mat 1 ℂ) : ℂ →* Mat 1 ℂ).comp
      ((Units.coeHom ℂ).comp (ψ.comp (Subgroup.inclusion (hle P))))
    refine ⟨ρ, ⟨N, fN, fun w _ hw => ?_⟩, ?_⟩
    · have := hN (Subgroup.inclusion (hle P) w) hw
      show (Matrix.scalar (Fin 1) ((ψ (Subgroup.inclusion (hle P) w) : ℂˣ) : ℂ) : Mat 1 ℂ) = 1
      rw [this]; simp
    · funext x
      rw [cS, if_pos hP]
      by_cases hx : x ∈ WW K P
      · rw [restrictConjCharacter_of_mem hx, ch, subgroupExtendByZero_of_mem₂ _ hx, subgroupExtendByZero_of_mem₂ _ (by simpa using hle P hx)]
        simp [ρ, Subgroup.inclusion]
      · rw [restrictConjCharacter_of_not_mem hx, ch, subgroupExtendByZero_of_not_mem _ hx]
  · by_cases hP : P.IsMaximal
    · have c := cj hP hs g
      rw [cS, cS, if_pos hP, if_pos (WeilDeligneTheory.max_smul s hP)]
      by_cases hg : g ∈ WW K P
      · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (c.2 hg)]
        have := ClassFieldsTheory.D.th_conj ψ (inv_mem hs) g
        simpa [ClassFieldsTheory.D.th] using this
      · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem (mt c.1 hg)]
    · rw [cS, cS, if_neg hP, if_neg (nm_smul hP)]; rfl
theorem ind_ind (h : F ≤ K) (h' : K ≤ K') (hS : IsCharacterSystem K' m Θ) : IndS F K (IndS K K' Θ) = IndS F K' Θ := by
  funext P g
  exact ind_trans (H := Gal F) (H₀ := Gal K) (H₁ := Gal K') (Gal_anti h) (Gal_anti h') hS.2.2
theorem res_res (h' : K ≤ K') : CharacterSystemRestriction K' (CharacterSystemRestriction K Θ) = CharacterSystemRestriction K' Θ := by
  funext P g
  show restrictConjCharacter (WW K' P) 1 (restrictConjCharacter (WW K P) 1 (Θ P)) g = restrictConjCharacter (WW K' P) 1 (Θ P) g
  by_cases hg : g ∈ WW K' P
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (by simpa using weilGroup_anti h' P hg)]
    simp
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]
end SolubleTowers.WeilGroupMonotonicity
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.WeilGroupMonotonicity
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL LocalLanglandsCorrespondence LocalLanglandsCorrespondence.mr
open SolubleTowers.N (PrimeIndexedFunctionSystem IndS CharacterSystemRestriction cS IsCharacterSystem Lvl LevAt)
variable {F K : Fld} [NumberField F] [NumberField K] {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb}

lemma char_mul_of_apply_eq_one {H : Subgroup G} {n : ℕ} (ρ : H →* Mat n ℂ) {u : G} (hu : u ∈ H) (h1 : ρ ⟨u, hu⟩ = 1) (g : G) :
    ch ρ (g * u) = ch ρ g := by
  by_cases hg : g ∈ H
  · rw [ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (mul_mem hg hu)]
    have : ρ ⟨g * u, mul_mem hg hu⟩ = ρ ⟨g, hg⟩ * ρ ⟨u, hu⟩ := map_mul ρ ⟨g, hg⟩ ⟨u, hu⟩
    rw [this, h1, mul_one]
  · rw [ch, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ fun e => hg (by simpa using mul_mem e (inv_mem hu))]

theorem lev_ex (h : F ≤ K) (hS : IsCharacterSystem K m Θ) (hP : P.IsMaximal) (N₀ : Fld) (f₀ : FiniteDimensional ℚ N₀) :
    ∃ N, Lvl F K N ∧ N₀ ≤ N ∧ LevAt F N Θ P := by
  let T := Gal F ⧸ (Gal K).subgroupOf (Gal F)
  haveI : Finite T := fin_q (Gal F) (Gal K)
  let Q : T → Ideal Zb := fun τ => ((τ.out : Gal F) : G)⁻¹ • P
  have hQ : ∀ τ, (Q τ).IsMaximal := fun τ => WeilDeligneTheory.max_smul _ hP
  have hc := fun τ => hS.1 (Q τ) (hQ τ)
  choose ρ hρ e using hc
  choose Nτ fτ hN using hρ
  have fK : FiniteDimensional ℚ K := inferInstance
  haveI := fun τ => fτ τ
  haveI : FiniteDimensional ℚ (⨆ τ, Nτ τ : Fld) := IntermediateField.finiteDimensional_iSup_of_finite
  haveI : FiniteDimensional ℚ ((N₀ ⊔ K) ⊔ ⨆ τ, Nτ τ : Fld) := inferInstance
  obtain ⟨N, fN, hM, nml⟩ := exists_normal ((N₀ ⊔ K) ⊔ ⨆ τ, Nτ τ : Fld)
  have l0 : N₀ ≤ N := (le_sup_left.trans le_sup_left).trans hM
  have l1 : K ≤ N := (le_sup_right.trans le_sup_left).trans hM
  have l2 : ∀ τ, Nτ τ ≤ N := fun τ => ((le_iSup Nτ τ).trans le_sup_right).trans hM
  refine ⟨N, ⟨fN, ⟨h.trans l1, fun g _ => nml g⟩, l1⟩, l0, fun t ht u hu g => ?_⟩
  let t' : Gal F := ⟨t⁻¹, inv_mem ht⟩
  let τ : T := QuotientGroup.mk t'
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal F)) t'
  have hbK : ((b : Gal F) : G) ∈ Gal K := Subgroup.mem_subgroupOf.1 b.2
  set a : G := ((b : Gal F) : G) with ha
  have eo : ((τ.out : Gal F) : G) = t⁻¹ * a := by
    show ((Quotient.out (QuotientGroup.mk t' : T) : Gal F) : G) = _
    rw [hb]; rfl
  have et : t • P = a • Q τ := by
    show t • P = a • ((τ.out : Gal F) : G)⁻¹ • P
    rw [eo, ← mul_smul]; congr 1; group
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hu
  rw [et] at h1 ⊢
  have key : ∀ x, Θ (a • Q τ) x = Θ (Q τ) (a⁻¹ * x * a) := fun x => by
    have := hS.2.2 a hbK (Q τ) (a⁻¹ * x * a)
    rwa [show a * (a⁻¹ * x * a) * a⁻¹ = x by group] at this
  rw [key, key]
  set u' := a⁻¹ * u * a with hu'
  have e1 : a⁻¹ * (g * u) * a = a⁻¹ * g * a * u' := by rw [hu']; group
  have m1 : u' ∈ Ine (Q τ) := mem_Ine_smul.1 h1
  have m2 : u' ∈ Gal N := by
    have := nml a⁻¹ u h2
    rwa [inv_inv] at this
  have m3 : u' ∈ LocalInertiaGroup K (Q τ) := Subgroup.mem_inf.2 ⟨m1, Gal_anti l1 m2⟩
  have m4 : u' ∈ WW K (Q τ) := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt K (Q τ) (hQ τ))).1 m3
  rw [e1, e τ]
  exact char_mul_of_apply_eq_one (ρ τ) m4 (hN τ ⟨u', m4⟩ m3 (Gal_anti (l2 τ) m2)) _

theorem res_ind (h : F ≤ K) {F₁ : Fld} [NumberField F₁] (hG : GalOver F F₁)
    (hp : ∀ g ∈ Gal F, ∃ a ∈ Gal K, a⁻¹ * g ∈ Gal F₁) (hS : IsCharacterSystem K m Θ) :
    CharacterSystemRestriction F₁ (IndS F K Θ) = IndS F₁ (K ⊔ F₁) (CharacterSystemRestriction (K ⊔ F₁) Θ) := by
  have hle : F ≤ F₁ := hG.1
  have hsup : ∀ x, x ∈ Gal (K ⊔ F₁) ↔ x ∈ Gal K ∧ x ∈ Gal F₁ := fun x => by rw [Gal_sup, Subgroup.mem_inf]
  let Y := Gal F₁ ⧸ (Gal (K ⊔ F₁)).subgroupOf (Gal F₁)
  haveI : Finite Y := fin_q (Gal F₁) (Gal (K ⊔ F₁))
  haveI : Fintype Y := Fintype.ofFinite Y
  let φ : Y → Gal F := fun y => ⟨((y.out : Gal F₁) : G), Gal_anti hle (y.out : Gal F₁).2⟩
  have inj : Function.Injective fun y => (QuotientGroup.mk (φ y) : Gal F ⧸ (Gal K).subgroupOf (Gal F)) := by
    intro y y' e
    have m := mem_q.1 e
    rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y']
    refine mem_q.2 ?_
    exact (hsup _).2 ⟨m, mul_mem (inv_mem (y.out : Gal F₁).2) (y'.out : Gal F₁).2⟩
  have surj : Function.Surjective fun y => (QuotientGroup.mk (φ y) : Gal F ⧸ (Gal K).subgroupOf (Gal F)) := by
    intro x
    set t : Gal F := Quotient.out x with ht
    obtain ⟨a, ha, haf⟩ := hp _ (inv_mem t.2)
    have hf : (t : G) * a ∈ Gal F₁ := by
      have := inv_mem haf
      simpa using this
    let f : Gal F₁ := ⟨(t : G) * a, hf⟩
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul ((Gal (K ⊔ F₁)).subgroupOf (Gal F₁)) f
    refine ⟨QuotientGroup.mk f, ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    refine mem_q.2 ?_
    have hcK : ((c : Gal F₁) : G) ∈ Gal K := ((hsup _).1 (Subgroup.mem_subgroupOf.1 c.2)).1
    show ((Quotient.out (QuotientGroup.mk f : Y) : Gal F₁) : G)⁻¹ * (t : G) ∈ Gal K
    rw [hc]
    have e : (((f * c : Gal F₁)) : G)⁻¹ * (t : G) = (((c : Gal F₁) : G) ⁻¹ * a⁻¹) := by
      show ((t : G) * a * ((c : Gal F₁) : G))⁻¹ * (t : G) = _
      group
    rw [e]
    exact mul_mem (inv_mem hcK) (inv_mem ha)
  funext P g
  by_cases hP : P.IsMaximal
  swap
  · show restrictConjCharacter (WW F₁ P) 1 (IndS F K Θ P) g = _
    rw [inducedSystem_eq_zero_of_not_isMaximal hS hP, conjRestriction_zero]
    symm
    rw [IndS]
    refine (finsum_congr fun t => ?_).trans finsum_zero
    show restrictConjCharacter _ 1 (Θ _) _ = 0
    rw [hS.2.1 _ (nm_smul hP), conjRestriction_zero]; rfl
  have hc : ∀ r ∈ Gal F₁, (g ∈ WW F₁ P ↔ r⁻¹ * g * r ∈ WW F₁ (r⁻¹ • P)) := fun r hr => by
    have := cj (K := F₁) (WeilDeligneTheory.max_smul r⁻¹ hP) hr (r⁻¹ * g * r)
    rwa [smul_inv_smul, show r * (r⁻¹ * g * r) * r⁻¹ = g by group] at this
  haveI := fin_q (Gal F) (Gal K)
  by_cases hg : g ∈ WW F₁ P
  · show restrictConjCharacter (WW F₁ P) 1 (IndS F K Θ P) g = LocalLanglandsCorrespondence.mr.ind (Gal F₁) (Gal (K ⊔ F₁)) (CharacterSystemRestriction (K ⊔ F₁) Θ) P g
    rw [restrictConjCharacter_of_mem hg]
    simp only [inv_one, one_mul, mul_one]
    rw [inducedSystem_apply, ind_eq_sum hS.2.2 φ ⟨inj, surj⟩, LocalLanglandsCorrespondence.mr.ind, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hr : ((y.out : Gal F₁) : G) ∈ Gal F₁ := (y.out : Gal F₁).2
    generalize ((y.out : Gal F₁) : G) = r at hr
    show Θ (r⁻¹ • P) (r⁻¹ * g * r) = restrictConjCharacter (WW (K ⊔ F₁) (r⁻¹ • P)) 1 (Θ (r⁻¹ • P)) (r⁻¹ * g * r)
    have hQ := WeilDeligneTheory.max_smul r⁻¹ hP
    have hx := (hc r hr).1 hg
    by_cases hk : r⁻¹ * g * r ∈ WW K (r⁻¹ • P)
    · rw [restrictConjCharacter_of_mem ((mem_weilGroup_sup_iff hQ hx).2 hk)]; simp
    · rw [restrictConjCharacter_of_not_mem (mt (mem_weilGroup_sup_iff hQ hx).1 hk), supp hS hk]
  · show restrictConjCharacter (WW F₁ P) 1 (IndS F K Θ P) g = LocalLanglandsCorrespondence.mr.ind (Gal F₁) (Gal (K ⊔ F₁)) (CharacterSystemRestriction (K ⊔ F₁) Θ) P g
    rw [restrictConjCharacter_of_not_mem hg, LocalLanglandsCorrespondence.mr.ind]
    symm
    refine (finsum_congr fun t => ?_).trans finsum_zero
    exact restrictConjCharacter_of_not_mem fun e => hg ((hc _ (t.out : Gal F₁).2).2 (weilGroup_anti le_sup_right _ e))
end SolubleTowers.WeilGroupMonotonicity
end
end
section
open NumberField
noncomputable section
namespace SolubleTowers.N
theorem syA : SyA := fun F K _ _ h m m' Θ Θ' =>
  ⟨fun hS => ⟨WeilGroupMonotonicity.isCharacterSystem_ind₂ LocalLanglandsCorrespondence.galA h hS, fun hS' => WeilGroupMonotonicity.proj hS hS',
      fun hS' => ⟨WeilGroupMonotonicity.isCharacterSystem_add LocalLanglandsCorrespondence.galA hS hS', WeilGroupMonotonicity.isCharacterSystem_mul₂ LocalLanglandsCorrespondence.galA hS hS', WeilGroupMonotonicity.ind_add'⟩,
      fun P hP N₀ f₀ => WeilGroupMonotonicity.lev_ex h hS hP N₀ f₀,
      fun F₁ _ hG hp => WeilGroupMonotonicity.res_ind h hG hp hS⟩,
    fun hS => WeilGroupMonotonicity.isCharacterSystem_res LocalLanglandsCorrespondence.galA h hS, fun ψ hψ => WeilGroupMonotonicity.isCharacterSystem_cS ψ hψ,
    fun K' _ hK => ⟨fun hS => WeilGroupMonotonicity.ind_ind h hK hS, WeilGroupMonotonicity.res_res hK⟩⟩
end SolubleTowers.N
end
end
