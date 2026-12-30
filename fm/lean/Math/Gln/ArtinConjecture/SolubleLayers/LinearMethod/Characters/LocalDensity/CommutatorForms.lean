import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.CharacterCase.DL
open Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R F G : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedField F] [NormedAlgebra (PadicAlgCl p) F] [IsUltrametricDist F] [CompleteSpace F]

def Coc (χ : K.fixingSubgroup →ₜ* Rˣ) (z : K.fixingSubgroup → R) : Prop := Continuous z ∧ ∀ g h, z (g * h) = z g + χ g * z h

def rep (χ : K.fixingSubgroup →ₜ* Rˣ) : K.fixingSubgroup →ₜ* Matrix Unit Unit R :=
  ⟨⟨⟨fun g => .of fun _ _ => χ g, by ext; simp⟩, fun _ _ => by ext; simp [Matrix.mul_apply]⟩,
    continuous_matrix fun _ _ => Units.continuous_val.comp χ.continuous⟩

section
variable {χ : K.fixingSubgroup →ₜ* Rˣ} {z : K.fixingSubgroup → R} {δ : Kˣ →ₜ* Rˣ}

@[simp] theorem rep_mulVec (g v i) : (rep χ g).mulVec v i = χ g * v () := Fintype.sum_unique fun j : Unit => (χ g : R) * v j

theorem mem_cocycles_rep_iff : (fun g _ => z g) ∈ cocycles (rep χ) ↔ Coc χ z :=
  and_congr (by simp [continuous_pi_iff]) (by simp [funext_iff])

theorem rep_eq (e : δ = onUnits χ) (w) : rep χ (weilToGalois w) = ofChar δ w := by ext; rw [ofChar_apply, e, onUnits_recip]; rfl

theorem exists_cl (e : δ = onUnits χ) (x : H δ) : ∃ z, Coc χ z ∧ cl δ z = x :=
  let ⟨z, h, k⟩ := exists_ofGal (rep_eq e) x; ⟨(z · ()), mem_cocycles_rep_iff.1 h, k⟩
end

variable {χ : K.fixingSubgroup →ₜ* Fˣ} {δ : Kˣ →ₜ* Fˣ} {V : H δ →ₗ[F] commutator K.fixingSubgroup → F}

variable (χ V) in
structure IsVal : Prop where
  eq : δ = onUnits χ
  val : ∀ z, Coc χ z → V (cl δ z) = fun g => z g.1

theorem factor {A B D : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B] [AddCommGroup D] [Module F D] (L : A →ₗ[F] B) (f : A →ₗ[F] D)
    (h : ∀ z, L z = 0 → f z = 0) : ∃ V : B →ₗ[F] D, ∀ z, V (L z) = f z := by
  obtain ⟨s, e⟩ := (L.ker.liftQ L le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨L.ker.liftQ f h ∘ₗ s, fun z => congrArg (L.ker.liftQ f h) (LinearMap.congr_fun e (Submodule.Quotient.mk z))⟩

theorem exists_isVal (e : δ = onUnits χ) : ∃ V, IsVal (δ := δ) χ V := by
  have r := rep_eq e
  obtain ⟨L, hL⟩ : ∃ L : cocycles (rep χ) →ₗ[F] H δ, ∀ z, L z = ofGal _ z.1 :=
    ⟨⟨⟨fun z => ofGal _ z.1, fun a b => ofGal_add r a.2 b.2⟩, fun t a => ofGal_smul r a.2 t⟩, fun _ => rfl⟩
  obtain ⟨V, h⟩ := factor L (⟨⟨fun z g => z.1 g.1 (), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : cocycles (rep χ) →ₗ[F] commutator K.fixingSubgroup → F)
    fun z o => funext fun g => by
      obtain ⟨v, hv⟩ := (ofGal_eq_zero r z.2).1 ((hL z).symm.trans o)
      have one : χ g.1 = 1 := Abelianization.commutator_subset_ker χ.toMonoidHom g.2
      change z.1 g.1 () = 0
      rw [hv, Pi.sub_apply, rep_mulVec, one]; simp
  refine ⟨V, e, fun z c => ?_⟩
  have := h ⟨_, mem_cocycles_rep_iff.2 c⟩
  rw [hL] at this; exact this

theorem IsVal.injective (h : IsVal χ V) {u} (ne : (δ u : F) - 1 ≠ 0) : Function.Injective V := (injective_iff_map_eq_zero V).2 fun x o => by
  obtain ⟨z, c, rfl⟩ := exists_cl h.eq x
  rw [h.val z c] at o
  rw [h.eq, onUnits_apply] at ne
  generalize art K u = a at ne
  refine (ofGal_eq_zero (rep_eq h.eq) (mem_cocycles_rep_iff.2 c)).2 ⟨fun _ => z a / (χ a - 1), fun g => funext fun _ => ?_⟩
  have m : a * g * a⁻¹ * g⁻¹ ∈ commutator _ := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top g)
  have := c.2 (a * g * a⁻¹ * g⁻¹) (g * a)
  rw [show z (a * g * a⁻¹ * g⁻¹) = 0 from congrFun o ⟨_, m⟩, show χ _ = 1 from Abelianization.commutator_subset_ker χ.toMonoidHom m,
    show a * g * a⁻¹ * g⁻¹ * (g * a) = a * g by group, c.2, c.2, Units.val_one] at this
  rw [Pi.sub_apply, rep_mulVec]; field_simp; linear_combination this

theorem IsVal.map (h : IsVal χ V) {ψ : K.fixingSubgroup →ₜ* Rˣ} {f : R →+* F} (s : Spec f (onUnits ψ) δ) (e : ∀ g, f (ψ g) = χ g) {z} (c : Coc ψ z) :
    V (s.map (cl _ z)) = fun g => f (z g.1) :=
  (congrArg V (map_ofGal (rep_eq rfl) s.over (mem_cocycles_rep_iff.2 c))).trans (h.val (f ∘ z) ⟨s.hom.cont.comp c.1, by simp only [Function.comp, c.2, map_add, map_mul, e, implies_true]⟩)

theorem isForm [CommGroup G] [TopologicalSpace G] {U : Set (Chars G F)} (hU : Chars.Affinoid U) (π : K.fixingSubgroup →ₜ* G)
    {δ : Chars G F → Kˣ →ₜ* Fˣ} {V : ∀ ψ, H (δ ψ) →ₗ[F] commutator K.fixingSubgroup → F} (h : ∀ ψ, IsVal (χ * ψ.comp π) (V ψ)) (g) :
    Blk.IsForm (Chars.monomials G F) U fun ψ => LinearMap.proj g ∘ₗ V ψ := fun s hs => by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact unifLim_empty _
  obtain ⟨R⟩ := Fn.nonempty p F hU.unif ne
  obtain ⟨η, e⟩ : ∃ η : K.fixingSubgroup →ₜ* R.Rˣ, ∀ ψ ∈ U, ∀ g, R.ev ψ (η g) = (χ * ψ.comp π) g := by
    obtain ⟨η, e⟩ := R.exists_char (fun ψ => ψ.comp π) (fun g => (Chars.Approx.apply (π g)).unif) fun ε h =>
      ((map_continuous π).tendsto' 1 1 (map_one π)).eventually (hU.equi ε h)
    exact ⟨.comp ⟨Units.map (algebraMap F R.R).toMonoidHom, Continuous.units_map _ (continuous_algebraMap F R.R)⟩ χ * η,
      fun ψ m g => (map_mul _ _ _).trans (congrArg₂ _ (R.ev_const ψ _) (e g ψ m))⟩
  have u : R.IsUniversalCharacter₂ (onUnits η) δ := fun ψ m => ⟨R.isHom ψ, fun u => by rw [(h ψ).eq]; exact e ψ m _⟩
  obtain ⟨x, hx⟩ := u.exists_cls hs
  obtain ⟨z, c, rfl⟩ := exists_cl rfl x
  exact (R.hol (z g.1)).congr fun ψ m => by rw [← hx ψ m]; exact (congrFun ((h ψ).map (u ψ m) (e ψ m) c) g).symm

end ArtinSoluble.L.CharacterCase.DL
