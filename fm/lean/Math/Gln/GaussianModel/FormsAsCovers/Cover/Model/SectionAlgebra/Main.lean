import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.ConvexDivisorSections
import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.CompositumVarieties
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Compositum
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricNumberLimits

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter FormsAsCovers.Powers FormsAsCovers.Graph Grand.Limit
open Grand.Volume (Exact)
open Grand.Variety (late emb HasPoints)
open FormsAsCovers.Tests (Stage)
open scoped Grand.Volume
noncomputable section
variable {Γ P E : Type} [Group Γ] [MulAction Γ P] [AddCommGroup E] {d m : ℕ} [Meets d P]

structure Sections (K : Type) [OpField K] {F : Type} [OpField F] (val : P → Val E) (Mono : E → (ℕ → F) → Prop) (σ : Γ → F →ₒ F) (move : Γ → E →+ E) where
  A : Type
  [ring : Ring A]
  [action : MulSemiringAction Γ A]
  all : Tests.Filtration (allConvex P) (d + 1) A
  whole : all.X = 0
  smul_mem (g : Γ) {D s} : s ∈ all.sec D → g • s ∈ all.sec (D <| g⁻¹ • ·)
  lim : UltraPower F late →+* A
  injective : Function.Injective lim
  smul_lim (g : Γ) (a) : g • lim a = lim (UltraPower.map late (σ g) a)
  lim_mem {φ a} : Mono φ a → lim (.mk late a) ∈ all.sec (val · φ)
  unit : AddChar E A
  commute (φ s) : Commute (unit φ) s
  smul_unit (g : Γ) (φ) : g • unit φ = unit (move g φ)
  unit_mem (φ) : unit φ ∈ all.sec (val · φ)
  tower {u : Set (P → ℝ)} {t : Set (A × (P → ℝ))} : u.Countable → u ⊆ units P → t.Countable → (∀ p ∈ t, p.1 ∈ all.sec p.2) →
    ∃ (S : ℕ → Stage K P) (big : _) (π : A ≃+* (Stage.tower S big).Ring), (∀ v ∈ u, ∀ᶠ n in late, (S n).Has v) ∧
      (∀ p ∈ t, π p.1 ∈ (Stage.tower S big).sec p.2) ∧ ∀ D s, π s ∈ (Stage.tower S big).sec D → s ∈ all.sec D

attribute [instance] Sections.ring Sections.action

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Powers.Factor} {φ : Powers.Flow k}
  {𝓚 : Compositum 𝓕 φ} {R : ∀ j, (𝓕 j).Ruler} {𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)} [Module ℚ E] {f : E →+ ∀ j, (𝓕 j).E}

section
variable {e : 𝓢.D = m} {𝒮 : Scalars (Op Ω) E (Op k.lin)} {V V' : Submodule ℚ E}

abbrev Chart.piece (A : Chart 𝓢 f e 𝒮 V) : Piece (Op k.lin) (UltraPower 𝒮.G late) ((𝓚.numbers 𝓢 e).comap f) where
  V := V
  X := A.X
  numbers := A.numbers.trans (JointVariety.comap_comap ..).symm
  iso := .ofBijective (UltraPower.map late A.hom) ⟨OpHom.injective _, (UltraPower.mk_surjective late).forall.2 fun s =>
    let ⟨t, e⟩ := A.onto.comp_left s; ⟨.mk late t, e ▸ UltraPower.map_mk ..⟩⟩

theorem Chart.Maps.piece {A : Chart 𝓢 f e 𝒮 V} {B : Chart 𝓢 f e 𝒮 V'} {σ g γ} (t : Twist 𝓢 f 𝒮 σ g γ) (h : A.Maps γ g B) :
    Piece.Maps (UltraPower.map late γ) g A.piece B.piece := by
  obtain ⟨i, j, a, b, mem⟩ := h
  refine ⟨⟨(UltraPower.map late i).toRingHom, j, (UltraPower.mk_surjective late).forall.2 fun c => ?_, fun ψ => (UltraPower.map_diag ..).trans (congrArg _ ?_), mem⟩,
    (UltraPower.mk_surjective late).forall.2 fun _ => show UltraPower.map late i (UltraPower.map late A.hom _) = UltraPower.map late B.hom _ by simp [a], b⟩
  · simp [Variety.emb_mk, ← A.const, a, t.const, B.const]
  · change i (A.X.x ψ) = B.X.x _
    rw [← A.unit, a, t.unit, ← b, B.unit]

end

theorem nonempty_sections [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op k.lin)] (e : 𝓢.D = m) (dim : m = d + 1) {σ : Γ → SitedFieldEmbedding Ω Ω} {move : Γ → E →+ E} {val : P → Val E}
    (one : ∀ A : Ω.Sub (Unit ⊕ Unit), σ 1 A = A) (mul : ∀ g h (A : Ω.Sub (Unit ⊕ Unit)), σ (g * h) A = σ g (σ h A)) (const : ∀ g {A : Ω.Sub (Unit ⊕ Unit)}, k A → σ g A = A)
    (move_one : ∀ ψ, move 1 ψ = ψ) (move_mul : ∀ g h ψ, move (g * h) ψ = move g (move h ψ))
    (tail : ∀ g M {Λ}, 0 < Λ → 𝓢.counter.tail (image (σ g) M) Λ = 𝓢.counter.tail M Λ)
    (mono : ∀ g {ψ a}, (𝓚.monos 𝓢).Mono (f ψ) a → (𝓚.monos 𝓢).Mono (f (move g ψ)) (OpHom.ofFEmb (σ g) ∘ a))
    {Q} (q : IsPolytope Q) (big : 0 < Volume.vol ((𝓚.numbers 𝓢 e).comap f) Q) (computes : Computes ((𝓚.numbers 𝓢 e).comap f) val)
    (mem_units : ∀ u, u ∈ units P ↔ ∃ ψ, (val · ψ) = u) (large : ∃ D : P → ℝ, IsConvex D ∧ 0 < Tests.volume (D ⊔ 0))
    (bounded : ∀ g : Γ, Bounded (g • · : P → P)) (orders : ∀ (g : Γ) p ψ, val p (move g ψ) = val (g⁻¹ • p) ψ) :
    Nonempty (Sections (Op k.lin) val (fun ψ => (𝓚.monos 𝓢).Mono (f ψ)) (OpHom.ofFEmb <| σ ·) move) := by
  classical
  subst dim
  let _ := Variety.algebraAlong ℚ (emb (Op k.lin) (Op Ω))
  obtain ⟨𝒮⟩ : Nonempty (Scalars (Op Ω) E (Op k.lin)) := inferInstance
  choose γ old unit using fun g => 𝒮.lift (.ofFEmb (σ g)) (f := move g) (Function.LeftInverse.injective (g := move g⁻¹) fun _ => by simp [← move_mul, move_one])
  have twist (g) : Twist 𝓢 f 𝒮 (σ g) (move g) (γ g) := ⟨tendsto_image (τ := σ g⁻¹) (by simp [← mul, one]) one_pos fun M Λ l => by rw [one_mul, tail g M l], mono g,
    fun a => by rw [← 𝒮.adjoins.tower, old]; exact congrArg _ (Op.graph_inj.1 ((graph_ofFEmb ..).trans (const g ((Volume.const_iff k).2 ⟨a, rfl⟩)))), old g, unit g⟩
  have γ_one (s) : UltraPower.map late (γ 1) s = s := by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    rw [𝒮.ext (φ := γ 1) (ψ := .id _) (fun a => (old ..).trans (congrArg _ (Op.graph_inj.1 ((graph_ofFEmb ..).trans (one _))))) fun ψ => by rw [unit, move_one]; rfl]
    exact UltraPower.map_mk ..
  have γ_mul (g h s) : UltraPower.map late (γ (g * h)) s = UltraPower.map late (γ g) (UltraPower.map late (γ h) s) := by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    have (a : Op Ω) : OpHom.ofFEmb (σ (g * h)) a = OpHom.ofFEmb (σ g) (OpHom.ofFEmb (σ h) a) := Op.graph_inj.1 (by simp only [graph_ofFEmb, mul])
    simp [𝒮.ext (φ := γ (g * h)) (ψ := (γ g).comp (γ h)) (by simp [old, this]) (by simp [unit, move_mul])]
  have larger {u : E → _} (mono : ∀ ψ, (𝓚.monos 𝓢).Mono (f ψ) (u ψ)) (χ g) {β : Type} [Finite β] (A : β → Σ V, Chart 𝓢 f e 𝒮 V) :=
    exists_larger d.succ_pos q big mono χ (twist g) (A · |>.2)
  let 𝒜 : Atlas (Op k.lin) (UltraPower 𝒮.G late) ((𝓚.numbers 𝓢 e).comap f) := ⟨.range fun A : Σ V, Chart 𝓢 f e 𝒮 V => A.2.piece, by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    obtain ⟨V, C, -, -, h⟩ := larger (𝓚.mono_units 𝓢 f) 0 1 ![A, B]
    replace h (b) := (h b).piece (twist 1)
    rw [funext γ_one, funext move_one] at h
    exact ⟨_, ⟨⟨V, C⟩, rfl⟩, h 0, h 1⟩, fun ψ => let ⟨V, C, m, _⟩ := larger (𝓚.mono_units 𝓢 f) ψ 1 ![]; ⟨⟨_, ⟨V, C⟩, rfl⟩, m⟩⟩
  let o : Orders P ((𝓚.numbers 𝓢 e).comap f) := ⟨val, mem_units, fun {Q} q => by simpa using! (computes (j := d + 1) (D := fun _ => Q) fun _ => q.toric).symm, large⟩
  have mem {V} (C : Chart 𝓢 f e 𝒮 V) (ψ : V) {s} (m : UltraPower.map late C.hom s ∈ C.X.𝒜 (· ψ)) : (fun _ => s) ∈ 𝒜.sec o (val · ψ) :=
    𝒜.const_mem o ⟨_, ⟨V, C⟩, rfl⟩ (Q := fun G : Val V => G ψ) (by fun_prop) m
  let _ : MulSemiringAction Γ (ℕ → UltraPower 𝒮.G late) :=
    { smul g s := UltraPower.map late (γ g) ∘ s
      one_smul _ := funext fun _ => γ_one _
      mul_smul _ _ _ := funext fun _ => γ_mul ..
      smul_zero g := funext fun _ => map_zero (UltraPower.map late (γ g))
      smul_one g := funext fun _ => map_one (UltraPower.map late (γ g))
      smul_add g _ _ := funext fun _ => map_add (UltraPower.map late (γ g)) ..
      smul_mul g _ _ := funext fun _ => map_mul (UltraPower.map late (γ g)) .. }
  refine ⟨ℕ → UltraPower 𝒮.G late, 𝒜.filtration o, rfl, fun g _ _ => Atlas.map_mem (γ := (UltraPower.map late (γ g)).toRingHom) (bounded g⁻¹) (orders g) ?_,
    (Pi.constRingHom ..).comp (UltraPower.map late (emb (Op Ω) 𝒮.G)).toRingHom, fun _ _ e => OpHom.injective _ (congrFun e 0),
    fun g => (UltraPower.mk_surjective late).forall.2 fun a => funext fun _ => show UltraPower.map late (γ g) _ = _ by simp [old], fun {ψ a} m => ?_,
    ((Pi.constRingHom ..).comp (UltraPower.diag late).toRingHom).toMonoidHom.compAddChar 𝒮.x, fun ψ s => funext fun n => ?_,
    fun g ψ => funext fun _ => show UltraPower.map late (γ g) _ = _ by simp [unit], fun ψ => ?_, fun a sub b h => ?_⟩
  · rintro ⟨_, A, rfl⟩
    obtain ⟨V, C, -, -, h⟩ := larger (𝓚.mono_units 𝓢 f) 0 g fun _ : Unit => A
    exact ⟨⟨_, ⟨V, C⟩, rfl⟩, (h ()).piece (twist g)⟩
  · obtain ⟨V, C, i, covers, -⟩ := larger (u := Function.update (𝓚.units f) ψ a) (fun χ => by by_cases e : χ = ψ <;> simp [e, m, 𝓚.mono_units 𝓢]) ψ 1 ![]
    have := C.X.𝒜_mono (add_zero _).le (C.X.mul_mem (C.X.unit_mem (φ := ⟨ψ, i⟩) fun _ => le_rfl) (C.X.mk_mem_iff.2 (covers.quot ⟨ψ, i⟩)))
    rw [show C.X.unit ⟨ψ, i⟩ = .mk late fun _ => C.X.x ⟨ψ, i⟩ from rfl, ← map_mul] at this
    exact mem C ⟨ψ, i⟩ (by simpa [Pi.mul_def, ← mul_assoc, ← AddChar.map_add_eq_mul, C.old] using this)
  · exact (Apart.of_fixed (x := UltraPower.diag late (𝒮.x ψ)) fun g => by rw [← map_smul, 𝒮.scalar]).commute
  · obtain ⟨V, C, i, -⟩ := larger (𝓚.mono_units 𝓢 f) ψ 1 ![]
    exact mem C ⟨ψ, i⟩ (s := UltraPower.diag late (𝒮.x ψ)) (by rw [UltraPower.map_diag, C.unit ⟨ψ, i⟩]; exact C.X.unit_mem fun _ => le_rfl)
  obtain ⟨X, a, b⟩ := ((𝒜.eventually_has o a sub).and (𝒜.eventually_mem o b h)).exists
  exact ⟨_, X.2, X.iso, a, b, fun _ _ => X.mem⟩

end
end FormsAsCovers.Cover.Model
