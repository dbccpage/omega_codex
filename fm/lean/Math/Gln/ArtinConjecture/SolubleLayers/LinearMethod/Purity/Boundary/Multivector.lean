import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Boundary.IdentityTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Purity₂.BoundaryIdentity
open Chars Multivectors
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C G G' V ι : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] {β δ δ₀ : Multivectors.Blocks N C K} {loc : ∀ v, (K v)ˣ →ₜ* G} {v : V}

def Holds (v : V) (x : ι → Position δ₀) (P : MvPolynomial (Bool × ι) C) (z : Multi δ) : Prop :=
  ∀ (Y : Bool → Position δ) (X : Bool × ι → Position δ), (∀ b a, a.1 ≠ v → HEq (X b a) (x b.2 a)) →
    (∀ b a, a.1 = v → X b a = Y b.1 a) → P.eval (fun b => z (X b)) = 0

def HoldsExp (Fr : ∀ v, Frame (K v)) (v : V) (x : ι → Position δ₀) (P : MvPolynomial (Bool × ι) C) (z : Multi δ) : Prop :=
  ∀ (c : Bool → Slot N K → C) (X : Bool × ι → Position δ), (∀ b a, a.1 ≠ v → HEq (X b a) (x b.2 a)) →
    (∀ b a, a.1 = v → X b a = c b.1 a • ePos Fr b.1 δ a) → P.eval (fun b => z (X b)) = 0

theorem exists_position (e : ∀ w ≠ v, δ w = δ₀ w) (x : Position δ₀) (Y : Position δ) :
    ∃ X : Position δ, (∀ a, a.1 ≠ v → HEq (X a) (x a)) ∧ ∀ a, a.1 = v → X a = Y a := by
  classical
  exact ⟨fun a => if h : a.1 = v then Y a else cast (by rw [e _ h]) (x a), fun a h => by simp [h], fun a h => dif_pos h⟩

theorem blk_mul (χ : Chars G C) (π : G →ₜ* G') (ψ : Chars G' C) :
    blk β loc (χ * ψ.comp π) = blk (blk β loc χ) (fun v => π.comp (loc v)) ψ :=
  funext₂ fun _ _ => ext_val fun u => by simp [mul_assoc]

theorem blk_triv (h : loc v = 1) (χ : Chars G C) : blk β loc χ v = β v := funext fun _ => ext_val fun u => by simp [h]

theorem isSec_const {K : PField p} {U : Set (Chars G C)} (hU : Affinoid U) {δ : Chars G C → Chars Kˣ C} {η : Chars Kˣ C}
    (e : ∀ χ, δ χ = η) (c : H η) {s : ∀ χ, H (δ χ)} (h : ∀ χ, HEq (s χ) c) : IsSec (monomials G C) U s := by
  obtain rfl : δ = fun _ => η := funext e
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => .id C, 1, η, c, hU.unif,
    fun _ => .const _, fun χ _ => ⟨fun _ => rfl, by simp, .refl η, (Blk.Spec.map_id _ _).trans (h χ).eq.symm⟩⟩

variable [NormedAlgebra ℚ_[p] C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsAlgClosed C] [Fintype V] [Finite ι] [NeZero N]
  [∀ v, HasQuad (K v)] [IsFiniteZpModule p G] {z : Chars G C → ∀ δ : Multivectors.Blocks N C K, Multi δ} {Fr : ∀ v, Frame (K v)} {k n : ℕ}
  {χ : Chars G C} {x : ι → Position (blk β loc χ)} {P : MvPolynomial (Bool × ι) C}

section
variable {π : G →ₜ* G'}
set_option quotPrecheck false
local notation "𝖣" => blk (blk β loc χ) (fun v => ContinuousMonoidHom.comp π (loc v))
local notation "𝖠" => Σ w : {w // w = v}, Fin N × Emb p (K w)

theorem exists_poly [IsFiniteZpModule p G'] [IsMulTorsionFree G'] (hp : p ≠ 2) (an : IsAnalytic β loc z) (triv : ∀ w ≠ v, π.comp (loc w) = 1)
    (x : ι → Position (blk β loc χ)) : ∃ X : ∀ ψ : Chars G' C, (∀ a : 𝖠, H (𝖣 ψ a.1 a.2.1)) → Bool × ι → Position (𝖣 ψ),
    (∀ ψ y b a (h : a.1 = v), X ψ y b a = y ⟨⟨a.1, h⟩, a.2.1, enum _ b.1 a.2.2⟩) ∧ (∀ ψ y b a, a.1 ≠ v → HEq (X ψ y b a) (x b.2 a)) ∧
    ∀ P : MvPolynomial (Bool × ι) C, Blk.PolyOn (K := fun a : 𝖠 => K a.1) (fun a (ψ : Chars G' C) => 𝖣 ψ a.1 a.2.1) {ψ | ∀ w i, Off (𝖣 ψ w i)}
      fun ψ y => P.eval fun b => z (χ * ψ.comp π) _ (X ψ y b) := by
  classical
  have hδ (ψ : Chars G' C) : 𝖣 ψ = blk β loc (χ * ψ.comp π) := (blk_mul χ π ψ).symm
  have same (ψ : Chars G' C) w (n : w ≠ v) : 𝖣 ψ w = blk β loc χ w := blk_triv (loc := fun v => π.comp (loc v)) (triv w n) ψ
  choose x' hx _ using fun ψ i => exists_position (same ψ) (x i) 0
  let j (t : Bool) (a : {a : Slot N K // a.1 = v}) : 𝖠 := ⟨⟨a.1.1, a.2⟩, a.1.2.1, enum _ t a.1.2.2⟩
  refine ⟨fun ψ y b a => if h : a.1 = v then y (j b.1 ⟨a, h⟩) else x' ψ b.2 a, fun ψ y b a h => dif_pos h,
    fun ψ y b a h => (heq_of_eq (dif_neg h)).trans (hx ψ b.2 a h), fun P => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro U hU ψ hψ
    obtain ⟨g, a, b, d, -⟩ := an.coset hp χ π hδ hU hψ.2 hψ.1
    exact ⟨g, _, a, b, .const (a.mul hU (.const c)).unif, fun ψ m n => ⟨d ψ m n, by simp⟩⟩
  | add P Q a b => simp only [map_add]; exact a.add b
  | mul_X P b a =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine a.mul (Blk.polyOn_multilinear (δ := fun (a : 𝖠) ψ => 𝖣 ψ a.1 a.2.1) hp (j b.1) (fun a U hU => Blk.isFam_twist hU _ _)
      (fun ψ => (z (χ * ψ.comp π) (𝖣 ψ)).domDomRestrict (·.1 = v) fun a => x' ψ b.2 a) (fun ψ h a => h _ _) fun U hU ψ hψ s hs => ?_)
    obtain ⟨g, a, n, d, e⟩ := an.coset hp χ π hδ hU hψ.2 hψ.1
    refine ⟨g, _, a, e (fun ψ a => if h : a.1 = v then s ⟨a, h⟩ ψ else x' ψ b.2 a) fun a => ?_, n, fun ψ m n => ⟨d ψ m n, rfl⟩⟩
    by_cases h : a.1 = v
    · simp only [dif_pos h]; exact hs ⟨a, h⟩
    · simp only [dif_neg h]; exact isSec_const hU (fun ψ => congrFun (same ψ _ h) _) _ (hx · b.2 a h)

theorem holds_of_exp [IsFiniteZpModule p G'] [IsMulTorsionFree G'] (hp : p ≠ 2) (an : IsAnalytic β loc z)
    (triv : ∀ w ≠ v, π.comp (loc w) = 1) (off : ∀ w i, Off (blk β loc χ w i))
    (full : ∀ l : (K v)ˣ →ₜ* Multiplicative ℚ_[p], ∃ L : G' →ₜ* Multiplicative ℚ_[p], ∀ u, L (π (loc v u)) = l u)
    (inj : (β v).Injective) {w : ℕ} (hw : ∀ i (σ : Emb p (K v)), wt (β v i) σ = w) {ψ₁ : Chars G' C}
    (h₁ : ∀ σ : Emb p (K v), wt ((χ * ψ₁.comp π).comp (loc v)) σ = 0)
    (h : ∀ η ∈ ball C .univ 2⁻¹, ∀ χ', χ' = χ * (ψ₁ * η).comp π → High k (χ'.comp (loc v)) → HoldsExp Fr v x P (z χ' (blk β loc χ'))) :
    Holds v x P (z χ (blk β loc χ)) := by
  classical
  obtain ⟨X, X₁, X₂, poly⟩ := exists_poly hp an triv x
  have hδ (ψ : Chars G' C) : 𝖣 ψ = blk β loc (χ * ψ.comp π) := (blk_mul χ π ψ).symm
  have wb (χ : Chars G C) i (σ : Emb p (K v)) : wt (blk β loc χ v i) σ = w + wt (χ.comp (loc v)) σ := by
    rw [← hw i σ, ← wt_mul]; rfl
  have e1 : χ * (1 : Chars G' C).comp π = χ := mul_one χ
  have D := Blk.density (V := {w // w = v}) (K := fun w => K w) (ι := fun _ => Fin N) (η := fun w => blk β loc χ w)
    (φ := fun w => π.comp (loc w)) hp (fun w => Fr w) ?_ ⟨?_, ?_⟩ (poly P) ψ₁ ?_ (ε := 2⁻¹) (by norm_num) (w + k) ?_ 1
    (by change ∀ w i, Off (𝖣 (1 : Chars G' C) w i); rwa [hδ, e1])
  · suffices Holds v x P (z (χ * (1 : Chars G' C).comp π) (𝖣 (1 : Chars G' C))) by rwa [hδ, e1] at this
    intro Y X' h h'
    choose r hr _ using fun w => Function.bijective_iff_has_inverse.1 (enum_bijective (K w)).1
    refine .trans ?_ (D (fun w i => by change Off (𝖣 (1 : Chars G' C) w i); rw [hδ, e1]; exact off _ _) fun a => Y (r _ a.2.2).1 ⟨a.1, a.2.1, (r _ a.2.2).2⟩)
    refine congrArg (P.eval ·) (funext fun b => congrArg _ (funext fun a => ?_))
    by_cases e : a.1 = v
    · rw [X₁ _ _ _ _ e, h' b a e]
      exact congrArg (β := H (𝖣 (1 : Chars G' C) a.1 a.2.1)) (fun q => Y q.1 ⟨a.1, a.2.1, q.2⟩) (hr a.1 (b.1, a.2.2)).symm
    · exact ((h b a e).trans (X₂ _ _ b a e).symm).eq
  · exact fun l => (full (l ⟨v, rfl⟩)).imp fun L h => by rintro ⟨_, rfl⟩; exact h
  · rintro ⟨_, rfl⟩ σ; exact ⟨_, fun i => wb χ i σ⟩
  · rintro ⟨_, rfl⟩ i j n
    exact (DFunLike.ne_iff.1 (inj.ne n)).imp fun u h => by simpa [sub_eq_zero, Units.ext_iff] using h
  · rintro ⟨_, rfl⟩ i σ
    exact ⟨w, by change wt (𝖣 ψ₁ _ i) σ = _; rw [hδ, wb, h₁]; simp⟩
  intro ψ _ m hi c
  have := h _ m (χ * ψ.comp π) (by rw [mul_div_cancel]) fun σ => by
    obtain ⟨a, lt, e⟩ := hi ⟨v, rfl⟩ 0 σ
    change wt (𝖣 ψ v 0) σ = _ at e
    rw [hδ, wb] at e
    exact ⟨a - w, by omega, by rw [Nat.cast_sub (by omega), ← e]; ring⟩
  rw [← hδ] at this
  refine this (fun t a => if h : a.1 = v then c ⟨⟨a.1, h⟩, a.2.1, enum _ t a.2.2⟩ else 0) _ (X₂ _ _) fun b a e => ?_
  rw [X₁ _ _ _ _ e, dif_pos e, ePos]
end

theorem far_exp (far : HasFar β loc z Fr k) {π : G →ₜ* Tor p n} (triv : ∀ w ≠ v, π.comp (loc w) = 1)
    (good : ∀ w ≠ v, Good (blk β loc χ w)) {E : Edge p (Tor p n)} (hD : E.D = ⊤) (hE : Blk.IsLocal E (π.comp (loc v)))
    {ψ₀ : Chars (Tor p n) C} (h₀ : ∀ σ : Emb p (K v), wt ((χ * ψ₀.comp π).comp (loc v)) σ = 0) (y : Tor p n →ₜ* Multiplicative ℤ_[p])
    (h : ∀ (κ : Chars (Tor p n) C) (θ : Chars (Multiplicative ℤ_[p]) C) y' χ', (∀ g, E.ℓ g = 1 → κ g = 1) → IsOfFinOrder θ → θ ≠ 1 →
      χ' = χ * (ψ₀ * κ * θ.comp (y * y' ^ p)).comp π → (∀ w, Good (blk β loc χ' w)) → Holds v x P (z χ' (blk β loc χ'))) (ζ : Roots p C) :
    E.Far fun m η => ∀ χ', χ' = χ * (E.θ ζ m * η).comp π → High k (χ'.comp (loc v)) → HoldsExp Fr v x P (z χ' (blk β loc χ')) := by
  classical
  have same (ψ : Chars (Tor p n) C) w (n : w ≠ v) : blk β loc (χ * ψ.comp π) w = blk β loc χ w := by
    rw [blk_mul]; exact blk_triv (loc := fun v => π.comp (loc v)) (triv w n) ψ
  choose u hu using far v
  choose f hf val using fun b : Bool × ι => hu b.1 _ π E triv hE χ good (x b.2)
  have key : E.Far fun m η => ∀ χ', χ' = χ * (E.θ ζ m * η).comp π → High k (χ'.comp (loc v)) →
      (HoldsExp Fr v x P (z χ' (blk β loc χ')) ↔ ∀ s : Bool → C, P.eval (fun b => s b.1 * f b (E.θ ζ m * η)) = 0) := by
    refine (Edge.Far.all val).mono fun m η _ val χ' e hi => ?_
    choose X X₁ X₂ using fun i => exists_position (δ := blk β loc χ') (e ▸ same _) (x i)
    have (b : Bool × ι) (c : Slot N K → C) (X' : Position (blk β loc χ')) (h₁ : ∀ a, a.1 ≠ v → HEq (X' a) (x b.2 a))
        (h₂ : ∀ a, a.1 = v → X' a = c a • ePos Fr b.1 _ a) :
        z χ' _ X' = (∏ a, if a.1 = v then c a else 1) * u b.1 m (χ'.comp (loc v)) * f b (E.θ ζ m * η) := by
      rw [mul_assoc, ← val b ζ χ' e hi _ (X₁ _ _) (X₂ _ _), ← smul_eq_mul, ← MultilinearMap.map_smul_univ]
      refine congrArg _ (funext fun a => ?_)
      split_ifs with e
      · rw [X₂ _ _ _ e, h₂ a e]
      · rw [one_smul]; exact ((h₁ a e).trans (X₁ _ _ a e).symm).eq
    refine ⟨fun h s => ?_, fun h c X h₁ h₂ => ?_⟩
    · obtain ⟨j, -⟩ := (enum_bijective (K v)).1.2 (K v).val
      let c t : Slot N K → C := Pi.mulSingle ⟨v, 0, j.2⟩ (s t / u t m (χ'.comp (loc v)))
      refine .trans (congrArg (P.eval ·) (funext fun b => ?_))
        (h c (fun b => X b.2 fun a => c b.1 a • ePos Fr b.1 _ a) (fun _ => X₁ _ _) fun _ => X₂ _ _)
      rw [this b (c b.1) _ (X₁ _ _) (X₂ _ _), Fintype.prod_eq_single ⟨v, 0, j.2⟩ fun a n => by simp [c, n]]
      simp [c]
    · rw [funext fun b => this b _ _ (h₁ b) (h₂ b)]
      exact h fun t => (∏ a, if a.1 = v then c t a else 1) * u t m (χ'.comp (loc v))
  suffices ∀ᶠ ψ in E.near C, ∀ s : Bool → C, P.eval (fun b => s b.1 * f b ψ) = 0 from
    (key.and (E.far_of_near ζ this)).mono fun m η _ h χ' e hi => (h.1 χ' e hi).2 h.2
  obtain ⟨e, he⟩ := id hE
  obtain ⟨μ, hμ⟩ := Chars.exists_char_padicLog_eq (p := p) (l := fun g => algebraMap ℚ_[p] C (e • (E.ℓ g).toAdd))
    ((continuous_algebraMap _ _).comp ((continuous_toAdd.comp E.ℓ.continuous).const_smul e)) (by simp)
  have ker g (h : E.ℓ g = 1) : μ g = 1 := (hμ g).2 (by simp [h])
  have wμ : ∀ σ : Emb p (K v), wt (μ.comp (π.comp (loc v))) σ = 1 := wt_of_log_norm _ <| by
    filter_upwards [Metric.tendsto_nhds.1 (Units.continuous_val.tendsto (1 : (K v)ˣ)) 1 one_pos] with u hu
    refine (congrFun algebraLog_eq_padicLog _).trans ((hμ (π.comp (loc v) u)).1.trans ?_)
    rw [(he u (by rwa [dist_eq_norm] at hu)).2, smul_smul, Int.units_mul_self, one_smul, Algebra.algebraMap_eq_smul_one]
  refine scaled_zero hD (fun b => ⟨(hf b).1.imp fun c h => Edge.HolAt.mono h c.le_succ, (hf b).2⟩) P ζ ker (fun o => E.ℓ_γ ?_)
    (bDense_cone C y) (ψ₀ * μ ^ (k + 1)) ?_
  · have := padicLog_eq_zero_of_isOfFinOrder ((Units.coeHom C).isOfFinOrder o)
    rwa [Units.coeHom_apply, (hμ _).1, map_eq_zero, smul_eq_zero_iff_eq] at this
  refine (key.and (E.far_of_near ζ (eventually_good C (blk β loc χ) (loc := fun v => π.comp (loc v)) hE))).mono ?_
  rintro m η - ⟨key, g⟩ _ ⟨θ, y', fin, ne, rfl⟩ j hη
  have eq : E.θ ζ m * η = ψ₀ * (E.θ ζ m * μ ^ (k + 1 + j)) * θ.comp (y * y' ^ p) := by rw [hη, pow_add _ _ j]; ac_rfl
  refine (key _ rfl fun σ => ⟨k + 1 + j, by omega, ?_⟩).1 fun c =>
    h (E.θ ζ m * μ ^ (k + 1 + j)) θ y' _ (fun g hg => by simp [ker g hg, E.θ_eq_one ζ m hg]) fin ne (by rw [eq]) (fun w => ?_)
      fun t a => c t a • ePos Fr t _ a
  · have : (χ * (E.θ ζ m * η).comp π).comp (loc v) = (χ * ψ₀.comp π).comp (loc v) * (E.θ ζ m).comp (π.comp (loc v)) *
        μ.comp (π.comp (loc v)) ^ (k + 1 + j) * pull ((y * y' ^ p).comp (π.comp (loc v))) θ := by
      rw [eq]; ext; simp [mul_assoc]
    rw [this, wt_mul, wt_mul, wt_mul, h₀, wt_θ_comp, wt_pow, wμ, wt_of_finOrder _ (MonoidHom.isOfFinOrder _ fin)]; ring
  by_cases e : w = v
  · rw [blk_mul, e]; exact g
  · rw [same _ w e]; exact good w e

theorem holds_of_cone [IsFiniteZpModule p G'] [IsMulTorsionFree G'] (hp : p ≠ 2) (an : IsAnalytic β loc z) (far : HasFar β loc z Fr k)
    (full : Blk.Full loc) (good : ∀ w, Good (blk β loc χ w)) (inj : (β v).Injective) {w : ℕ}
    (hw : ∀ i (σ : Emb p (K v)), wt (β v i) σ = w) {q : G →ₜ* G'} (hq : ∀ w ≠ v, ∀ u, q (loc w u) = 1)
    {E : Edge p G} (hE : Blk.IsLocal E (loc v)) (ℓ : G' →ₜ* Multiplicative ℚ_[p]) (hℓ : ∀ u, ℓ (q (loc v u)) = E.ℓ (loc v u))
    {ψ₀ : Chars G' C} (h₀ : ∀ σ : Emb p (K v), wt ((χ * ψ₀.comp q).comp (loc v)) σ = 0)
    (y : G →ₜ* Multiplicative ℤ_[p]) (hy : ∀ w ≠ v, ∀ u, y (loc w u) = 1)
    (h : ∀ (ψ : Chars G' C) (θ : Chars (Multiplicative ℤ_[p]) C) (y' : G →ₜ* Multiplicative ℤ_[p]) χ',
      (∀ w ≠ v, ∀ u, y' (loc w u) = 1) → IsOfFinOrder θ → θ ≠ 1 →
      χ' = χ * ψ.comp q * θ.comp (y * y' ^ p) → (∀ w, Good (blk β loc χ' w)) → Holds v x P (z χ' (blk β loc χ'))) :
    Holds v x P (z χ (blk β loc χ)) := by
  classical
  obtain ⟨n, π, hπ, fac⟩ := exists_torus (p := p) {g | ∃ w ≠ v, ∃ u, loc w u = g}
  obtain ⟨q, rfl⟩ := fac q (by rintro _ ⟨w, n, u, rfl⟩; exact hq w n u)
  obtain ⟨y, rfl⟩ := fac y (by rintro _ ⟨w, n, u, rfl⟩; exact hy w n u)
  have triv w (n : w ≠ v) : π.comp (loc w) = 1 := ContinuousMonoidHom.ext fun u => hπ _ ⟨w, n, u, rfl⟩
  let E' : Edge p (Tor p n) := .of (ℓ.comp q) ⊤ (.subgroup ⊤ isClosed_univ) ⟨π (loc v _), trivial, (hℓ _).trans_ne hE.gen_ne⟩
  obtain ⟨ζ⟩ := Roots.nonempty (p := p) (C := C)
  have F := far_exp (x := x) (P := P) far triv (fun w _ => good w) (E := E') rfl
    (Exists.imp (fun e h u hu => ⟨trivial, (congrArg _ (hℓ u)).trans (h u hu).2⟩) hE) (ψ₀ := ψ₀.comp q) h₀ y (fun κ θ y' χ' ker fin ne e => by
      obtain ⟨κ, rfl, -⟩ := exists_extend (p := p) q κ fun g hg => ker g ((congrArg ℓ hg).trans (map_one ℓ))
      refine h (ψ₀ * κ) θ (y'.comp π) χ' (fun w n u => (congrArg y' (hπ _ ⟨w, n, u, rfl⟩)).trans (map_one y')) fin ne ?_
      rw [e]; ext; simp [mul_assoc]) ζ
  obtain ⟨m, ev, F⟩ := (Nat.frequently_even.and_eventually (F.translate (ψ₀.comp q) 2⁻¹ (by norm_num))).exists
  refine holds_of_exp (Fr := Fr) (k := k) hp an triv (fun w => (good w).1) (fun l => ?_) inj hw (ψ₁ := E'.θ ζ m * ψ₀.comp q) (fun σ => ?_)
    fun η hη χ' e => F ev η hη χ' (by rw [e, mul_assoc])
  · obtain ⟨L, hL⟩ := full (Pi.mulSingle v l)
    obtain ⟨L, rfl⟩ := fac L (by rintro _ ⟨w, n, u, rfl⟩; simp [hL, n])
    exact ⟨L, by simpa using hL v⟩
  · have : (χ * (E'.θ ζ m * ψ₀.comp q).comp π).comp (loc v) = (E'.θ ζ m).comp (π.comp (loc v)) * (χ * ψ₀.comp (q.comp π)).comp (loc v) :=
      ContinuousMonoidHom.ext fun u => mul_left_comm _ _ _
    rw [this, wt_mul, h₀, wt_θ_comp, add_zero]

end ArtinSoluble.L.Purity₂.BoundaryIdentity
