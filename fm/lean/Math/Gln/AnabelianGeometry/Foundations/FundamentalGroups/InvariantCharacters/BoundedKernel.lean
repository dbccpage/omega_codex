import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.FoxDerivatives
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Density
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.OpenNormalSubgroups
noncomputable section
open Classical Multiplicative Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.BoundedKernel
open FoxDerivatives FinitelyManyOpenNormalSubgroups
variable {l d : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {x : Fin d → G}
theorem pg (c : ℕ) (ι : Type) : IsPGroup l (Multiplicative (ι → ZMod (l ^ c))) := fun g =>
  ⟨c, toAdd.injective (by ext i; simp [-Nat.cast_pow])⟩
theorem co {n : ℕ} [NeZero n] (hp : IsPGroup l (Multiplicative (Fin d → ZMod n))) (h : CgFreeOn l x) : ∃ a : G → Fin d → ZMod n, Function.Surjective a ∧
    (∀ i, a (x i) = Pi.single i 1) ∧ (∀ j, ∃ ch : G →* Multiplicative (ZMod n), IsOpen (ch.ker : Set G) ∧ ∀ g, toAdd (ch g) = a g j) ∧
    ∀ ch : G →* Multiplicative (ZMod n), IsOpen (ch.ker : Set G) → ∀ g, toAdd (ch g) = (fun j => toAdd (ch (x j))) ⬝ᵥ a g := by
  obtain ⟨a, ha, hx⟩ := h.2 _ hp fun i => ofAdd (Pi.single i 1)
  have key : ∀ v : Fin d → ZMod n, ∃ ch : G →* Multiplicative (ZMod n), IsOpen (ch.ker : Set G) ∧ ∀ g, toAdd (ch g) = v ⬝ᵥ toAdd (a g) := fun v =>
    ⟨MonoidHom.mk' (fun g => ofAdd (v ⬝ᵥ toAdd (a g))) (fun g h => by simp [dotProduct_add]),
      Subgroup.isOpen_mono (fun g hg => by simp [MonoidHom.mem_ker.1 hg]) ha, fun _ => rfl⟩
  refine ⟨fun g => toAdd (a g), fun v => ?_, fun i => by simp only [hx]; rfl, fun j => by simpa using key (Pi.single j 1), fun ch hc g => ?_⟩
  · have : (∏ i, (ofAdd (Pi.single i 1) : Multiplicative (Fin d → ZMod n)) ^ (v i).val) ∈ a.range :=
      prod_mem fun i _ => pow_mem (MonoidHom.mem_range.2 ⟨_, hx i⟩) _
    obtain ⟨g, hg⟩ := this
    refine ⟨g, ?_⟩
    ext j
    simp [-ZMod.natCast_val, ZMod.natCast_zmod_val, hg, toAdd_prod, Finset.sum_apply, Pi.single_apply]
  · obtain ⟨c, h1, h2⟩ := key fun j => toAdd (ch (x j))
    rw [← h2, homEq_of_dense h.1 c ch h1 hc fun i => toAdd.injective (by simp [h2, hx])]
theorem cnt (h : CgFreeOn l x) {J : Type} (e : J ≃ Fin d) (y : J → G) (hy : Dense ((Subgroup.closure (Set.range (y ∘ e.symm)) : Subgroup G) : Set G)) :
    FrI l ∅ y := by
  intro Q _ _ hQ v
  choose f f1 f2 using h.2 Q hQ
  have u : ∀ a b : G →* Q, IsOpen (a.ker : Set G) → IsOpen (b.ker : Set G) → (∀ i, a (y i) = b (y i)) → a = b :=
    fun a b ha hb hh => homEq_of_dense hy a b ha hb fun i => hh _
  have : Function.Injective fun (w : Fin d → Q) i => f w (y (e.symm i)) := fun w w' hw => by
    ext i
    rw [← f2 w, ← f2 w', homEq_of_dense hy _ _ (f1 w) (f1 w') (congrFun hw)]
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective this (v ∘ e.symm)
  have hw' : ∀ i, f w (y i) = v i := fun i => by simpa using congrFun hw (e i)
  exact ⟨f w, ⟨f1 w, by simp, hw'⟩, fun b hb => u _ _ hb.1 (f1 w) fun i => by rw [hb.2.2, hw']⟩
theorem ext [Fact l.Prime] [CompactSpace G] [TotallyDisconnectedSpace G] (hP : CgProL l G) (h : CgFreeOn l x) {ι : Type} [Fintype ι] (y : ι → G)
    (hy : ∀ v : ι → ZMod l, ∃ ch : G →* Multiplicative (ZMod l), IsOpen (ch.ker : Set G) ∧ ∀ i, toAdd (ch (y i)) = v i) :
    ∃ (r : ℕ) (w : Fin r → G), FrI l ∅ (Sum.elim y w) := by
  have hp := pg (l := l) 1 (Fin d)
  rw [pow_one] at hp
  obtain ⟨a, a1, -, -, a4⟩ := co hp h
  have li : LinearIndependent (ZMod l) fun i => a (y i) := Fintype.linearIndependent_iff.2 fun c hc i => by
    obtain ⟨ch, h1, h2⟩ := hy (Pi.single i 1)
    have := congrArg (fun v => (fun j => toAdd (ch (x j))) ⬝ᵥ v) hc
    simpa [dotProduct_sum, ← a4 ch h1, h2, Pi.single_apply] using this
  obtain ⟨W, hW⟩ := (Submodule.span (ZMod l) (Set.range fun i => a (y i))).exists_isCompl
  have hr := Submodule.finrank_add_eq_of_isCompl hW
  rw [finrank_span_eq_card li, Module.finrank_fin_fun] at hr
  let b := Module.finBasis (ZMod l) W
  choose w hw using fun i => a1 (b i).1
  let e : ι ⊕ Fin (Module.finrank (ZMod l) W) ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hr)
  refine ⟨_, w, cnt h e _ (cgA1Dense_holds l G d Fact.out hP _ fun c₁ c₂ hc => ?_)⟩
  let t : G →* (⊤ : Subgroup G) := (MonoidHom.id G).codRestrict _ fun _ => trivial
  have tc : Continuous t := continuous_id.subtype_mk _
  have b1 := a4 (c₁.1.comp t) (c₁.2.preimage tc)
  have b2 := a4 (c₂.1.comp t) (c₂.2.preimage tc)
  generalize (fun j => toAdd ((c₁.1.comp t) (x j))) = v₁ at b1
  generalize (fun j => toAdd ((c₂.1.comp t) (x j))) = v₂ at b2
  have hc' : ∀ i, v₁ ⬝ᵥ a (Sum.elim y w i) = v₂ ⬝ᵥ a (Sum.elim y w i) := fun i => by
    rw [← b1, ← b2]; have := hc (e i); simp only [Function.comp, e.symm_apply_apply] at this; exact congrArg toAdd this
  let E := LinearMap.eqLocus (dotProductBilin (ZMod l) (ZMod l) v₁ : (Fin d → ZMod l) →ₗ[ZMod l] ZMod l) (dotProductBilin (ZMod l) (ZMod l) v₂)
  have hE : ⊤ ≤ E := by
    rw [← hW.sup_eq_top]
    refine sup_le (Submodule.span_le.2 ?_) fun u hu => ?_
    · rintro _ ⟨i, rfl⟩; exact hc' (.inl i)
    · have := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this]
      exact sum_mem fun i _ => E.smul_mem _ (hw i ▸ hc' (.inr i))
  exact Subtype.ext (MonoidHom.ext fun g => toAdd.injective ((b1 g.1).trans ((hE (x := a g.1) trivial).trans (b2 g.1).symm)))
theorem eig (hl : l ≠ 0) (h : CgFreeOn l x) (σ : G → G) (c m : ℕ)
    (hm : ∀ ch : G →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set G) → ∃ ch' : G →* Multiplicative (ZMod (l ^ c)), IsOpen (ch'.ker : Set G) ∧ ∀ g, ch g ^ m = ch' (σ g) / ch' g)
    (ch : G →* Multiplicative (ZMod (l ^ c))) (ho : IsOpen (ch.ker : Set G)) (hσ : ∀ g, ch (σ g) = ch g) (g : G) : (m : ZMod (l ^ c)) ^ d * toAdd (ch g) = 0 := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl⟩
  obtain ⟨a, -, a2, a3, a4⟩ := co (pg c _) h
  choose t t1 t2 using a3
  choose u u1 u2 using fun j => hm _ (t1 j)
  let T : Matrix (Fin d) (Fin d) (ZMod (l ^ c)) := Matrix.of fun i => a (σ (x i)) - a (x i)
  have hT : ∀ ch : G →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set G) → ∀ i, (T *ᵥ fun j => toAdd (ch (x j))) i = toAdd (ch (σ (x i)) / ch (x i)) := fun ch ho i => by
    rw [toAdd_div, a4 ch ho (σ _), a4 ch ho (x i), ← dotProduct_sub, dotProduct_comm]; rfl
  have e : T * (Matrix.of fun j k => toAdd (u k (x j))) = (m : ZMod (l ^ c)) • 1 := by
    ext i k
    refine (hT _ (u1 k) i).trans ?_
    rw [← u2, toAdd_pow, t2, a2]
    simp [one_apply, Pi.single_apply, eq_comm]
  have e2 := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at e2
  have z : (T *ᵥ fun j => toAdd (ch (x j))) = 0 := funext fun i => by rw [hT ch ho, hσ, div_self']; rfl
  have z2 := congrArg (T.adjugate *ᵥ ·) z
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at z2
  rw [← e2, a4 ch ho g, mul_right_comm, ← smul_eq_mul T.det, ← smul_dotProduct, z2, zero_dotProduct, zero_mul]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.BoundedKernel
