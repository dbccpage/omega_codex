import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.CentralElements
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.TwistSatakeParameters
open TransferCuspidality.LocalUnitEmbedding TransferCuspidality.UnitaryCharacterForms TransferCuspidality.CentralCharacterOfForm
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem sat_of (π : AutomorphicRepresentation.Rep F n) (hW : π.W = ⊥) {v : Pl F} {a : Multiset ℂ} (h : π.HasSatakeParameters v a) :
    ∃ φ ∈ π.V, φ ≠ 0 ∧ RamanujanSelberg.Sat v φ a := by
  obtain ⟨hc, φ, h1, h2, h3, h4⟩ := h
  rw [hW] at h2 h4
  refine ⟨φ, h1, fun e => h2 (by simp [e]), hc, fun k hk g => congrFun (h3 k hk) g, fun ϖ hϖ i hi g => ?_⟩
  have := h4 ϖ hϖ i hi
  rw [Submodule.mem_bot, sub_eq_zero] at this
  rw [this]
  rfl
theorem sat_to (π : AutomorphicRepresentation.Rep F n) (hW : π.W = ⊥) {v : Pl F} {a : Multiset ℂ} {φ : G F n → ℂ} (h1 : φ ∈ π.V) (h0 : φ ≠ 0)
    (h : RamanujanSelberg.Sat v φ a) : π.HasSatakeParameters v a := by
  refine ⟨h.1, φ, h1, ?_, fun k hk => funext fun g => h.2.1 k hk g, fun ϖ hϖ i hi => ?_⟩
  · rw [hW]; simpa using h0
  · rw [hW, Submodule.mem_bot, sub_eq_zero]
    exact funext fun g => h.2.2 ϖ hϖ i hi g
def pc (η : G F 1 →* ℂˣ) : (Ad F)ˣ →* ℂˣ where
  toFun z := η (blockScalarDiagonal 1 z)
  map_one' := by rw [scalarDiagonal_one₂, map_one]
  map_mul' z w := by rw [scalarDiagonal_mul₂, map_mul]
theorem heckeCharacter_local_unramified (η : G F 1 →* ℂˣ) (v : Pl F) {c t : ℂ} (t0 : t ≠ 0) (hs : RamanujanSelberg.Sat v (t • fun g => (η g : ℂ)) {c}) :
    (∀ y : (v.adicCompletionIntegers F)ˣ, pc η (iv v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom y)) = 1) ∧
      ∀ ϖ, Unif v ϖ → (pc η (iv v ϖ) : ℂ) = c := by
  refine ⟨fun y => ?_, fun ϖ hϖ => ?_⟩
  · have := hs.2.1 (blockScalarDiagonal 1 (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom y)) ⟨blockScalarDiagonal 1 y, map_scalarDiagonal₂ _ _⟩ 1
    rw [finiteEmbedding_scalarDiagonal, one_mul] at this
    apply Units.ext
    simpa [pc, t0] using this
  · have e1 : ({c} : Multiset ℂ).esymm 1 = c := by simpa using esymm_card ({c} : Multiset ℂ)
    have := hs.2.2 ϖ hϖ 1 le_rfl 1
    rw [hecke_cen v _ (fun y => generalLinear_one_mul_comm _ _) _ hs.2.1, finiteEmbedding_scalarDiagonal, one_mul, e1] at this
    have h' : t * (pc η (iv v ϖ) : ℂ) = c * t := by simpa [pc] using this
    exact mul_left_cancel₀ t0 (h'.trans (mul_comm _ _))
end TransferCuspidality.R.TwistSatakeParameters
namespace TransferCuspidality.R
open TransferCuspidality.LocalUnitEmbedding TransferCuspidality.UnitaryCharacterForms TransferCuspidality.CentralCharacterOfForm TransferCuspidality.R.TwistSatakeParameters
theorem twa : AutomorphicRepresentation.Checks → TransferCuspidality.R.TWa := fun hC F _ _ n π π' χ v a c h1 h2 ht hs hc => by
  obtain ⟨φ, hφ, h0, sφ⟩ := sat_of π h1.1.2.1 hs
  obtain ⟨e, he, e0, se⟩ := sat_of χ ht.1.1.2.1 hc
  obtain ⟨η, -, -, hV⟩ := ((hC.2.2.2 F).2 χ.V).1 ⟨χ, ht.1.1, rfl⟩
  have hη : (fun g => (η g : ℂ)) ∈ χ.V := by
    rw [hV]; exact Submodule.mem_span_singleton_self _
  have n0 : (fun g => (η g : ℂ)) ≠ 0 := fun z => Units.ne_zero (η 1) (congrFun z 1)
  rw [hV, Submodule.mem_span_singleton] at he
  obtain ⟨t, rfl⟩ := he
  have t0 : t ≠ 0 := fun z => e0 (by simp [z])
  obtain ⟨l1, l2⟩ := heckeCharacter_local_unramified η v t0 se
  have hm : tf φ (pc η) ∈ π'.V := by
    have := (ht.2 _ hη n0 φ).1 hφ
    convert this using 1
    exact funext fun g => mul_comm _ _
  refine sat_to π' h2.1.2.1 hm (fun z => h0 (funext fun g => ?_)) (satake_twist₃ v sφ l1 l2)
  have := congrFun z g
  simpa [tf] using this
theorem twistCriterion_of_satakeFamilyBasics : TransferCuspidality.R.SatakeFamilyBasics → TransferCuspidality.R.TWa → TransferCuspidality.R.TWb → TransferCuspidality.R.TwistCriterion := fun hD ha hb F _ _ n π π' χ a a' c h1 h2 h3 p1 p2 p3 => by
  have fw : ∀ π'' : AutomorphicRepresentation.Rep F n, IsUnitaryCuspidal π'' → Twist π χ π'' → Par π'' (tw c a) := fun π'' u t => by
    filter_upwards [p1, p3] with v s1 s3
    exact ha F n π π'' χ v (a v) (c v) h1 u t s1 s3
  refine ⟨fun t => ((hD F).uniq n π' a' _ h2 p2).1 (fw π' h2 t), fun e => ?_⟩
  obtain ⟨π'', u, t⟩ := hb F n π χ h1 h3
  have : π'' = π' := (hD F).eq n π'' π' (tw c a) u h2 (fw π'' u t) (((hD F).uniq n π' a' _ h2 p2).2 e)
  exact this ▸ t
end TransferCuspidality.R
