import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.CubicForms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
variable {K : Type} [Field K] {g : ℕ} {U : Submodule K (Fin g × Bool → K)}
  {n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → K) →ₗ[K] (Fin g × Bool → K)}

def of_Key (n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → K) →ₗ[K] (Fin g × Bool → K)) : Prop :=
  ∀ σ : Fin g × Bool → Fin g × Bool → Fin g × Bool → Fin g × Bool → K,
    (∀ c d, of_con (fun a b => σ a b c d) = 0) → (∀ a d, of_con (fun b c => σ a b c d) = 0) →
    (∀ a b, of_con (σ a b) = 0) → of_con (fun r s => n (fun a b c => σ a b c s) r + n (σ r) s) = 0

theorem contraction_fst_snd_eq_zero_of_pureTripleTensorSpan (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0) {Z : Submodule K (Fin g × Bool → K)}
    {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K} (h : τ ∈ pureTripleTensorSpan U U Z) (c : Fin g × Bool) :
    of_con (fun a b => τ a b c) = 0 := by
  refine pureTripleTensorSpan_induction (P := fun σ => of_con (fun a b => σ a b c) = 0) (fun a ha b hb d _ => ?_) of_con_zero
    (fun x y hx hy => (of_con_add _ _).trans (by rw [hx, hy, add_zero]))
    (fun a x hx => (of_con_mul a _).trans (by rw [hx, mul_zero])) h
  refine (of_con_congr (B' := fun r s => d c * (a r * b s)) fun r s => mul_comm _ _).trans ?_
  rw [of_con_mul]
  exact mul_eq_zero_of_right _ (hU a ha b hb)

theorem contraction_last_two_mem {X Y Z : Submodule K (Fin g × Bool → K)} {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K}
    (h : τ ∈ pureTripleTensorSpan X Y Z) : (fun a => of_con (τ a)) ∈ X := by
  refine pureTripleTensorSpan_induction (P := fun σ => (fun a => of_con (σ a)) ∈ X) (fun a ha b _ d _ => ?_) ?_
    (fun x y hx hy => ?_) (fun a x hx => ?_) h
  · convert X.smul_mem (intersectionFormOnCoords b d) ha using 1
    funext r
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, intersectionFormOnCoords, ← of_con_mul]
    exact of_con_congr fun _ _ => mul_assoc _ _ _
  · convert X.zero_mem using 1
    funext r; exact of_con_zero
  · convert X.add_mem hx hy using 1
    funext r; exact of_con_add _ _
  · convert X.smul_mem a hx using 1
    funext r; exact of_con_mul _ _

theorem contraction_snd_thd_eq_zero_of_pureTripleTensorSpan (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0) {X : Submodule K (Fin g × Bool → K)}
    {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K} (h : τ ∈ pureTripleTensorSpan X U U) (c : Fin g × Bool) :
    of_con (τ c) = 0 := by
  refine pureTripleTensorSpan_induction (P := fun σ => of_con (σ c) = 0) (fun a _ b hb d hd => ?_) of_con_zero
    (fun x y hx hy => (of_con_add _ _).trans (by rw [hx, hy, add_zero]))
    (fun a x hx => (of_con_mul a _).trans (by rw [hx, mul_zero])) h
  refine (of_con_congr (B' := fun r s => a c * (b r * d s)) fun r s => mul_assoc _ _ _).trans ?_
  rw [of_con_mul]
  exact mul_eq_zero_of_right _ (hU b hb d hd)

theorem mul_right_mem_pureTripleTensorSpan {X Y Z W : Submodule K (Fin g × Bool → K)} {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K}
    (h : τ ∈ pureTripleTensorSpan X Y Z) {ψ : Fin g × Bool → K} (hψ : ψ ∈ W) :
    (∀ r, (fun b c d => τ r b c * ψ d) ∈ pureTripleTensorSpan Y Z W) ∧ ∀ s, (fun r => n (fun b c d => τ r b c * ψ d) s) ∈ X := by
  refine pureTripleTensorSpan_induction (P := fun σ => (∀ r, (fun b c d => σ r b c * ψ d) ∈ pureTripleTensorSpan Y Z W) ∧
    ∀ s, (fun r => n (fun b c d => σ r b c * ψ d) s) ∈ X) (fun a ha b hb d hd => ?_) ?_
    (fun x y hx hy => ?_) (fun a x hx => ?_) h
  · have e : ∀ r, (fun b' c d' => pureTripleTensor a b d r b' c * ψ d') = a r • pureTripleTensor b d ψ := fun r => by
      funext s t u; simp only [pureTripleTensor, Pi.smul_apply, smul_eq_mul]; ring
    simp only [e, map_smul]
    refine ⟨fun r => Submodule.smul_mem _ _ (pureTripleTensor_mem hb hd hψ), fun s => ?_⟩
    convert X.smul_mem (n (pureTripleTensor b d ψ) s) ha using 1
    funext r; exact mul_comm _ _
  · have e : ∀ r : Fin g × Bool, (fun b c d => (0 : Fin g × Bool → Fin g × Bool → Fin g × Bool → K) r b c * ψ d) = 0 :=
      fun r => by funext s t u; simp
    simp only [e, map_zero]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => X.zero_mem⟩
  · have e : ∀ r, (fun b c d => (x + y) r b c * ψ d) = (fun b c d => x r b c * ψ d) + fun b c d => y r b c * ψ d :=
      fun r => by funext s t u; simp only [Pi.add_apply]; ring
    simp only [e, map_add]
    exact ⟨fun r => Submodule.add_mem _ (hx.1 r) (hy.1 r), fun s => X.add_mem (hx.2 s) (hy.2 s)⟩
  · have e : ∀ r, (fun b c d => (a • x) r b c * ψ d) = a • fun b c d => x r b c * ψ d :=
      fun r => by funext s t u; simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [e, map_smul]
    exact ⟨fun r => Submodule.smul_mem _ _ (hx.1 r), fun s => X.smul_mem a (hx.2 s)⟩

theorem contraction_mul_right_eq_zero_of_pureTripleTensorSpan (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0) {X Y : Submodule K (Fin g × Bool → K)}
    {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K} (h : τ ∈ pureTripleTensorSpan X Y U) {ψ : Fin g × Bool → K} (hψ : ψ ∈ U)
    (a b : Fin g × Bool) : of_con (fun c d => τ a b c * ψ d) = 0 :=
  contraction_snd_thd_eq_zero_of_pureTripleTensorSpan hU ((mul_right_mem_pureTripleTensorSpan (n := 0) h hψ).1 a) b

theorem of_right (hK : of_Key n) {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K} (ψ : Fin g × Bool → K)
    (h1 : ∀ c, of_con (fun a b => τ a b c) = 0) (h2 : ∀ a, of_con (τ a) = 0)
    (h3 : ∀ a b, of_con (fun c d => τ a b c * ψ d) = 0)
    (h4 : of_con (fun r s => n (fun b c d => τ r b c * ψ d) s) = 0) : intersectionFormOnCoords (n τ) ψ = 0 := by
  have := hK (fun a b c d => τ a b c * ψ d)
    (fun c d => by rw [of_con_congr (B' := fun a b => ψ d * τ a b c) fun _ _ => mul_comm _ _, of_con_mul, h1, mul_zero])
    (fun a d => by rw [of_con_congr (B' := fun b c => ψ d * τ a b c) fun _ _ => mul_comm _ _, of_con_mul, h2, mul_zero]) h3
  rw [of_con_add, h4, add_zero] at this
  rw [← this]
  refine of_con_congr fun r s => ?_
  have e : (fun a b c => τ a b c * ψ s) = ψ s • τ := by funext a b c; exact mul_comm _ _
  rw [e, map_smul]
  exact mul_comm _ _

theorem of_n0 (h0 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, n (pureTripleTensor a b c) = 0) : pureTripleTensorSpan U U U ≤ LinearMap.ker n :=
  Submodule.span_le.2 (by rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩; exact h0 a ha b hb c hc)

theorem intersectionFormOnCoords_eq_zero_of_top_fst (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0) (hK : of_Key n)
    (h0 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, n (pureTripleTensor a b c) = 0) {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K}
    (h : τ ∈ pureTripleTensorSpan ⊤ U U) (h1 : ∀ c, of_con (fun a b => τ a b c) = 0) : ∀ ψ ∈ U, intersectionFormOnCoords (n τ) ψ = 0 := fun ψ hψ =>
  of_right hK ψ h1 (contraction_snd_thd_eq_zero_of_pureTripleTensorSpan hU h) (contraction_mul_right_eq_zero_of_pureTripleTensorSpan hU h hψ) ((of_con_congr fun r s =>
    congrFun (of_n0 h0 ((mul_right_mem_pureTripleTensorSpan (n := n) h hψ).1 r)) s).trans of_con_zero)

theorem intersectionFormOnCoords_add_eq_zero_of_top_snd (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0) (hK : of_Key n)
    (h0 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, n (pureTripleTensor a b c) = 0) {τ σ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K}
    (h : τ ∈ pureTripleTensorSpan ⊤ U U) (h' : σ ∈ pureTripleTensorSpan U ⊤ U) (h1 : ∀ c, of_con (fun a b => (τ + σ) a b c) = 0)
    (h2 : ∀ a, of_con (σ a) = 0) : ∀ ψ ∈ U, intersectionFormOnCoords (n (τ + σ)) ψ = 0 := by
  intro ψ hψ
  refine of_right hK ψ h1 (fun a => (of_con_add _ _).trans (by rw [contraction_snd_thd_eq_zero_of_pureTripleTensorSpan hU h, h2, add_zero])) (fun a b => ?_) ?_
  · refine (of_con_congr (B' := fun c d => τ a b c * ψ d + σ a b c * ψ d) fun _ _ => add_mul _ _ _).trans ?_
    rw [of_con_add, contraction_mul_right_eq_zero_of_pureTripleTensorSpan hU h hψ, contraction_mul_right_eq_zero_of_pureTripleTensorSpan hU h' hψ, add_zero]
  · have e : ∀ r, n (fun b c d => (τ + σ) r b c * ψ d) = n fun b c d => σ r b c * ψ d := fun r => by
      have : (fun b c d => (τ + σ) r b c * ψ d) = (fun b c d => τ r b c * ψ d) + fun b c d => σ r b c * ψ d := by
        funext s t u; simp only [Pi.add_apply]; ring
      rw [this, map_add, of_n0 h0 ((mul_right_mem_pureTripleTensorSpan (n := n) h hψ).1 r), zero_add]
    simp only [e]
    refine contraction_eq_zero_of_cols_mem_rows_orthogonal U _ (mul_right_mem_pureTripleTensorSpan h' hψ).2 fun r => intersectionFormOnCoords_eq_zero_of_top_fst hU hK h0 ((mul_right_mem_pureTripleTensorSpan (n := n) h' hψ).1 r) fun d => ?_
    rw [of_con_congr (B' := fun b c => ψ d * σ r b c) fun _ _ => mul_comm _ _, of_con_mul, h2, mul_zero]

theorem of_lt {X Y Z W : Submodule K (Fin g × Bool → K)} {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K}
    (h : τ ∈ pureTripleTensorSpan X Y Z) {ψ : Fin g × Bool → K} (hψ : ψ ∈ W) (s : Fin g × Bool) :
    (fun a b c => ψ a * τ b c s) ∈ pureTripleTensorSpan W X Y := by
  refine pureTripleTensorSpan_induction (P := fun σ => (fun a b c => ψ a * σ b c s) ∈ pureTripleTensorSpan W X Y) (fun a ha b hb d _ => ?_) ?_
    (fun x y hx hy => ?_) (fun a x hx => ?_) h
  · convert Submodule.smul_mem _ (d s) (pureTripleTensor_mem hψ ha hb) using 1
    funext r t u; simp only [pureTripleTensor, Pi.smul_apply, smul_eq_mul]; ring
  · convert Submodule.zero_mem _ using 1
    funext r t u; simp
  · convert Submodule.add_mem _ hx hy using 1
    funext r t u; simp only [Pi.add_apply]; ring
  · convert Submodule.smul_mem _ a hx using 1
    funext r t u; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem intersectionFormOnCoords_eq_zero_of_top_thd (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0) (hK : of_Key n)
    (h0 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, n (pureTripleTensor a b c) = 0) {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K}
    (h : τ ∈ pureTripleTensorSpan U U ⊤) (h2 : ∀ a, of_con (τ a) = 0) : ∀ ψ ∈ U, intersectionFormOnCoords (n τ) ψ = 0 := by
  intro ψ hψ
  have := hK (fun a b c d => ψ a * τ b c d) (fun c d => contraction_fst_snd_eq_zero_of_pureTripleTensorSpan hU (of_lt h hψ d) c)
    (fun a d => by rw [of_con_mul, contraction_fst_snd_eq_zero_of_pureTripleTensorSpan hU h, mul_zero]) (fun a b => by rw [of_con_mul, h2, mul_zero])
  rw [intersectionFormOnCoords_antisymm, neg_eq_zero, ← this]
  refine of_con_congr fun r s => ?_
  have e : (fun b c d => ψ r * τ b c d) = ψ r • τ := rfl
  rw [of_n0 h0 (of_lt h hψ s), e, map_smul]
  simp

end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
