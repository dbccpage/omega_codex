import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.BoxedBlocks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FixedAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing
open GaussianFoundations.TestsBoundedBy (even)
open Submodule (map_le_iff_le_comap)

variable {P P' P₀ K Ψ α ι : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ]
  {V : Boxes.Surface K Ψ P₀} {D₀ : V.Offset} {z : P₀ → ℝ} {C : Boxes.Cross V z} {π : Boxes.Link V X'}

theorem exists_remove {J N : Type} {𝒱} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {T : Boxes.Total N X' 𝒱} (B : Boxes.BoxBlockData J D₀ T π C) (j) {A D x} {c : ℕ}
    {u : X'.self.flat.Fnˣ} (room : Boxes.Room (B.a j) B.κ A) (le : A ≤ c • π.pull C.A) (mem : x ∈ X'.self.wideSec A) (unit : u.1 ∈ X'.self.wideSec (D - A)) :
    ∃ Z ≤ T.row (B.a j - B.κ + D), (T.row (B.a j)).map (T.w (u * x)) ≤ (T.row (B.a j)).map (T.w u) ⊔ Z ∧ Z.comap (T.w u) ≤ B.lo j := by
  refine ⟨(T.row (B.a j - B.κ + A)).map (T.w u), (T.map_le unit).trans T.congr, ?_, ?_⟩
  · rw [T.w.map_mul, Module.End.mul_eq_comp, Submodule.map_comp, ← Submodule.map_sup]
    exact Submodule.map_mono ((T.map_le mem).trans (by simpa only [one_smul] using T.remove (Z := T.Z) room 1))
  rw [Submodule.comap_map_eq_of_injective ((Module.End.isUnit_iff _).1 (u.isUnit.map T.w)).1]
  exact le_sup_of_le_left (T.le_loc.trans (T.loc_mono le_rfl c (add_le_add le_rfl le)))

variable [NeZero d'] [Fintype α] [DecidableEq α] [Fintype ι] {list : Option α → Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {U : P' → ℝ} {t : ℝ} {E : Diagonal.Base X'}
  {wide : ℕ → Set (UltraPower X'.F tripleUltrafilter)} {β : Set (X'.self.Fn →ₒ X'.self.Fn)} {F₀ : Subring X'.F} {κ : Diagonal.Kernel E wide β F₀} (fl : ScaledKernel κ t) {f : Lined ι X X'}
  {Λ : Degrees K Ψ} {δ : f.link.Lowering κ.S Λ} (s : Script list δ n (t • g) U) {A : Native X'} (L : A.Limit)

theorem Script.wild_eq (x) : s.b.wild (fl.scene L.host) (fl.φ x) = L.w (termwise X' (s.b.g⁻¹ • ev x)) := by
  have : s.b.g⁻¹ • ev (fl.φ x) = fl.φ (s.b.g⁻¹ • ev x) := by rw [map_smul fl.φ]; exact congrArg _ (map_move even _ (map_smul fl.φ) x).symm
  exact (congrArg L.host.y ((congrArg (fun y => fl.ψ (κ.S.ι y)) this).trans (fl.flows.back _))).trans (L.y_raise _)

theorem Script.wild_central {x} (c : x ∈ Subring.center X'.self.Fn) : s.b.wild (fl.scene L.host) (fl.φ x) = L.w (termwise X' x) := by
  obtain ⟨γ, e⟩ := exists_move_eq even x
  exact (s.wild_eq fl L x).trans (congrArg (fun y => L.w (termwise X' y)) (by rw [show ev x = _ from e]; simp only [FormsAsCovers.Near.Lift.fixed_of_central c]))

theorem Script.exists_wide (pos : 0 < t) {x} (m : x ∈ secs X' (s.a • U)) : ∃ y ∈ X'.self.wideSec ((s.a / t) • U), s.b.wild (fl.scene L.host) x = L.w y := by
  obtain ⟨y, rfl⟩ := fl.flows.onto x
  obtain ⟨γ, e⟩ := exists_move_eq even y
  exact ⟨_, mem_sections_iff_termwise.1 (smul_mem_sections₃ _ (Set.mem_of_eq_of_mem e (smul_mem_sections₃ γ (fl.flows.secs.1 (by rwa [smul_smul, mul_div_cancel₀ _ pos.ne']))))), s.wild_eq fl L y⟩

instance : Module L.R (fl.scene L.host).N := (fl.scene L.host).right

instance : SMulCommClass κ.S.Φ L.R (fl.scene L.host).N := ⟨fun a r v => (L.host.y (fl.ψ a)).map_smul r v⟩

abbrev ScaledKernel.total [Boxes.Faithful L] {Γ ρ} {a : P' → ℝ} (free : Boxes.IsFree A Γ ρ) (cv : IsConvex a) (large : IsLarge a) : Boxes.Total (fl.scene L.host).N X' (valuesOf (fl.scene L.host)) :=
  free.total L cv large

theorem Script.passes [Boxes.Faithful L] {Γ ρ} {a : P' → ℝ} {cv large} {free : Boxes.IsFree A Γ ρ} (pos : 0 < t) (B : Boxes.BoxBlockData (Block α) D₀ (fl.total (a := a) L free cv large) π C)
    (whole : B.Z .top = L.lim (Γ a) ∧ B.b .top = 0) (le : ∀ k ≠ .top, B.a k + (s.a / t) • U ≤ B.a .top ∧ B.g k + (s.a / t) • U ≤ B.g .top) :
    s.Passes (𝓢 := fl.scene L.host) B.blocks := fun k ne x m => by
  obtain ⟨y, m, eq⟩ := s.exists_wide fl L pos m
  have h := B.wild m whole (le k ne).1 (le k ne).2
  rw [eq]; rintro _ (rfl | rfl)
  exacts [map_le_iff_le_comap.1 h.1, map_le_iff_le_comap.1 h.2]

end FormsAsCovers.Summit.Far.Subquotient₃
