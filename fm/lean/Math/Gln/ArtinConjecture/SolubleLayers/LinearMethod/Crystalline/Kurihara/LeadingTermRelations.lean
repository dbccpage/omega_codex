import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.LeadingTerm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.Kur
open Chars Multivectors
open Blk (IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C]
  [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β δ : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {E : Edge p G} {Fr : ∀ v, Frame (K v)} {B : ∀ v, Blk.Bd (Fr v)} {t : Bool}
  {f f' : ∀ χ : Chars G C, Multi (blk β loc χ)}

variable (B t) in
def InHalf (x : Position δ) : Prop := ∀ a, x a ∈ Submodule.span A ((B a.1).h _ '' cmType (K a.1) t)

abbrev NoColl (δ : Blocks N A K) : Prop := ∀ v i, Off (δ v i)

open Function in
theorem exists_sign (h : Position δ) (r : ∀ a : Slot N K, Fin (half (K a.1))) :
    ∃ u : A, ∀ z : Multi δ, Alt z → z (fun a => h ⟨a.1, a.2.1, r a⟩) = u * z h := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (Slot N K), ∀ a ∉ s, r a = a.2.2 := ⟨.univ, by simp⟩
  induction s using Finset.induction generalizing r with
  | empty => obtain rfl := funext fun a => hs a (by simp); exact ⟨1, fun _ _ => (one_mul _).symm⟩
  | insert a s _ ih =>
    obtain ⟨v, i, j⟩ := a
    by_cases inj : Injective (β := Fin (half (K v))) fun j => r ⟨v, i, j⟩
    swap
    · obtain ⟨j, k, e, ne⟩ := not_injective_iff.1 inj
      exact ⟨0, fun z alt => (alt _ v i j k ne (by simp only; rw [e])).trans (zero_mul _).symm⟩
    obtain ⟨k, e : r ⟨v, i, k⟩ = j⟩ := Finite.surjective_of_injective inj j
    obtain ⟨u, hu⟩ := ih (update (update r ⟨v, i, k⟩ (r ⟨v, i, j⟩)) ⟨v, i, j⟩ (r ⟨v, i, k⟩)) fun a m => by
      rcases eq_or_ne a ⟨v, i, j⟩ with rfl | ne
      · simpa
      have := hs a (by simp [ne, m])
      rwa [update_of_ne ne, update_of_ne (by rintro rfl; exact ne (by rw [← e, this]))]
    rcases eq_or_ne k j with rfl | ne
    · rw [update_eq_self, update_eq_self] at hu; exact ⟨u, hu⟩
    refine ⟨-u, fun z alt => ?_⟩
    have ne' : (⟨v, i, k⟩ : Slot N K) ≠ ⟨v, i, j⟩ := by simpa
    set x : Position δ := fun a => h ⟨a.1, a.2.1, r a⟩
    let b (y y' : Blk.H (δ v i)) := z (update (update x ⟨v, i, k⟩ y) ⟨v, i, j⟩ y')
    have b0 (y) : b y y = 0 := alt _ v i k j ne (by rw [update_of_ne ne', update_self, update_self])
    have b1 (y y' w) : b w (y + y') = b w y + b w y' := z.map_update_add ..
    have b2 (y y' w) : b (y + y') w = b y w + b y' w := by simp only [b, update_comm ne']; exact z.map_update_add ..
    have := b0 (x ⟨v, i, j⟩ + x ⟨v, i, k⟩)
    rw [b1, b2, b2, b0, b0, zero_add, add_zero] at this
    rw [neg_mul, ← hu z alt, eq_neg_iff_add_eq_zero, ← this]
    simp only [b]; congr 2
    · rw [update_eq_self, update_eq_self]
    have up (r a y) := funext (apply_update (β := fun a : Slot N K => Blk.H (δ a.1 a.2.1)) (fun a j => h ⟨a.1, a.2.1, j⟩) r a y)
    exact (up ..).trans (by rw [up])

theorem InHalf.exists_mul {x : Position δ} (h : InHalf B t x) : ∃ u : A, ∀ z : Multi δ, Alt z → z x = u * z (hPos B t δ) := by
  have (a : Slot N K) : x a ∈ Submodule.span A (.range fun j => (B a.1).h (δ a.1 a.2.1) (enum _ t j)) := by
    refine Submodule.span_mono ?_ (h a)
    rintro _ ⟨σ, m, rfl⟩
    obtain ⟨⟨s, j⟩, rfl⟩ := (enum_bijective _).1.2 σ
    obtain rfl : s = t := by simpa [cmType, (enum_bijective _).2] using m
    exact ⟨j, rfl⟩
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (this a)
  choose u hu using exists_sign (hPos B t δ)
  refine ⟨∑ r : ∀ a : Slot N K, Fin (half (K a.1)), (∏ a, c a (r a)) * u r, fun z alt => ?_⟩
  rw [← funext hc, z.map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [z.map_smul_univ, mul_assoc, ← hu r z alt]; rfl

variable (f) in
def IsReg : Prop := ∀ U, Affinoid U → ∀ χ ∈ U, NoColl (blk β loc χ) → ∀ s : ∀ χ, Position (blk β loc χ),
  (∀ a, IsSec (monomials G C) U (s · a)) → ∃ g : Chars G C → C, Approx U g ∧ g χ ≠ 0 ∧ (∀ ψ ∈ U, g ψ ≠ 0 → NoColl (blk β loc ψ)) ∧
    Approx U fun ψ => g ψ • f ψ (s ψ)

theorem IsReg.add (h : IsReg f) (k : IsReg f') : IsReg (f + f') := fun U u χ m o s hs => by
  obtain ⟨⟨g, a, b, c, d⟩, g', a', b', -, d'⟩ := And.intro (h U u χ m o s hs) (k U u χ m o s hs)
  exact ⟨_, a.mul u a', mul_ne_zero b b', fun ψ m e => c ψ m (left_ne_zero_of_mul e), ((a'.smul u d).add (a.smul u d')).congr
    fun ψ _ => by simp [smul_smul, mul_comm]⟩

theorem IsReg.smul (h : IsReg f) {e : Chars G C → A} (k : Hol e) : IsReg fun χ => e χ • f χ := fun U u χ m o s hs =>
  let ⟨g, a, b, c, d⟩ := h U u χ m o s hs; ⟨g, a, b, c, by simpa using (k U u).mul u d⟩

variable (C β loc E) in
structure Dense : Prop where
  odd : p ≠ 2
  full : Blk.Full loc
  distinct : Blk.Distinct C β
  isLocal : ∀ v, Blk.IsLocal E (loc v)

theorem IsReg.eq_zero (h : IsReg f) (d : Dense C β loc E) (z : ∀ᶠ χ in E.near C, NoColl (blk β loc χ) → ∀ x, InHalf B t x → f χ x = 0)
    {χ} (o : NoColl (blk β loc χ)) (x) : f χ x = 0 := by
  have := Blk.polyOn_multilinear (δ := fun a : Σ v, Fin N × Emb p (K v) => Blk.twist (C := C) (β a.1 a.2.1) (loc a.1))
    (Z := {χ | NoColl (blk β loc χ)}) d.odd (fun a : Slot N K => ⟨a.1, a.2.1, enum _ t a.2.2⟩) (fun _ _ u => Blk.isFam_twist u _ _) f
    (fun _ o _ => o _ _) fun U u χ m s hs =>
      let ⟨g, a, b, c, d⟩ := h U u χ m.2 m.1 (fun χ a => s a χ) hs; ⟨g, _, a, d, b, fun ψ m e => ⟨c ψ m e, rfl⟩⟩
  let e (v) := Equiv.ofBijective _ (enum_bijective (K v)).1
  refine (congrArg (f χ) (funext fun a => ?_)).trans (Blk.density_bd d.odd (fun v => (B v).toBd₀) d.full d.distinct d.isLocal this
    (z.mono fun χ z o x hx => z o _ fun a => by simpa only [(enum_bijective _).2] using hx ⟨a.1, a.2.1, enum _ t a.2.2⟩) χ o o
    fun a => x ⟨a.1, a.2.1, ((e a.1).symm a.2.2).2⟩)
  exact congrArg (β := Blk.H (blk β loc χ a.1 a.2.1)) (fun j : Bool × _ => x ⟨a.1, a.2.1, j.2⟩) ((e a.1).symm_apply_apply (t, a.2.2)).symm

section
variable {loc' : ∀ v, (K v)ˣ →ₜ* G'} {z : Chars G' C → ∀ δ : Blocks N A K, Multi δ} (an : IsAnalytic β loc' z) (d : Dense C β loc E)
  {φ : G' →ₜ* G} {l : G' →ₜ* Multiplicative ℤ_[p]} (hφ : ∀ v u, φ (loc' v u) = loc v u) (hl : ∀ v u, l (loc' v u) = 1) {m : ℕ}

theorem blk_eq {χ : Chars G C} {ψ : Chars G' C} (h : ∀ v u, χ (loc v u) = ψ (loc' v u)) : blk β loc χ = blk β loc' ψ :=
  by funext v i; simp only [blk, Blk.twist]; rw [DFunLike.ext (χ.comp (loc v)) (ψ.comp (loc' v)) (h v)]

include an d hφ hl
theorem isReg_lead (h : ∀ χ, NoColl (blk β loc χ) → ∀ x, Lead (fun ξ => z (χ.comp φ * ξ.comp l) _ x) m (f χ x)) : IsReg f := by
  intro U u χ mem o s hs
  let pr (χ : Chars G C) (ξ : Disc p C) : Chars (G × Multiplicative ℤ_[p]) C := χ.comp (.fst ..) * ξ.comp (.snd ..)
  have e₁ (χ ξ) : (pr χ ξ).comp (.inl ..) = χ := by ext; simp [pr]
  have e₂ (χ ξ) : 1 * (pr χ ξ).comp (φ.prod l) = χ.comp φ * ξ.comp l := by ext; simp [pr]
  have u' : Affinoid (Set.image2 pr U (Disc.half p C)) := ((u.comp (.fst ..)).mul (Disc.affinoid.comp (.snd ..))).mono
    (Set.image2_subset_iff.2 fun χ a ξ b => Set.mul_mem_mul ⟨χ, a, rfl⟩ ⟨ξ, b, rfl⟩)
  have one : 1 ∈ Disc.half p C := by simp [ball]
  obtain ⟨g, a, b, c, k⟩ := an.coset d.odd 1 (φ.prod l) (δ := fun ψ => blk β loc (ψ.comp (.inl ..)))
    (fun ψ => blk_eq fun v u => by simp [hφ, hl]) u' (Set.mem_image2_of_mem mem one) (by rwa [e₁])
  specialize k (fun _ => s _) fun a => (hs a).comp u'.unif (·.comp (.inl ..)) (by rintro _ ⟨χ, a, ξ, -, rfl⟩; simpa only [e₁])
    (by rintro _ ⟨x, rfl⟩; exact (Approx.apply _).unif)
  have left {W : Type} [NormedAddCommGroup W] [NormedSpace C W] {F : _ → W} (h : Approx (Set.image2 pr U (Disc.half p C)) F) (ξ)
      (b : ξ ∈ Disc.half p C) : Approx U fun χ => F (pr χ ξ) := by
    have e (χ) : pr χ ξ = ξ.comp (.snd ..) * χ.comp (.fst ..) := DFunLike.ext _ _ fun _ => mul_comm ..
    simpa only [e] using h.affine u (ξ.comp (.snd ..)) (.fst ..) fun χ a => ⟨χ, a, ξ, b, e χ⟩
  obtain ⟨M, hM⟩ := k.unif.bdd u'.unif
  have off {χ ξ} (a : χ ∈ U) (b : ξ ∈ Disc.half p C) (e : g (pr χ ξ) ≠ 0) : NoColl (blk β loc χ) :=
    e₁ χ ξ ▸ c _ (Set.mem_image2_of_mem a b) e
  refine ⟨_, left a 1 one, b, fun ψ a => off a one, Lead.approx (m := m) (M := M) ?_ (left k) ?_ fun χ mem => ?_⟩
  · exact fun χ a => k.affine Disc.affinoid (χ.comp (.fst ..)) (.snd ..) fun ξ b => ⟨χ, a, ξ, b, rfl⟩
  · exact fun χ a ξ b => hM _ ⟨χ, a, ξ, b, rfl⟩
  by_cases o : NoColl (blk β loc χ)
  · exact ((h χ o (s χ)).smul (.of_approx (a.affine Disc.affinoid (χ.comp (.fst ..)) (.snd ..) fun ξ b => ⟨χ, mem, ξ, b, rfl⟩))).congr
      fun ξ _ => by rw [e₁, e₂]
  · rw [of_not_not (mt (off mem one) o), zero_smul]
    exact Lead.zero.congr fun ξ b => by rw [of_not_not (mt (off mem b) o), zero_smul]

theorem exists_lead (h : ∀ᶠ χ in E.near C, ∀ x : Position (blk β loc χ), InHalf B t x → ∃ v, Lead (fun ξ => z (χ.comp φ * ξ.comp l) _ x) m v) :
    ∃ f : ∀ χ : Chars G C, Multi (blk β loc χ), ∀ χ, NoColl (blk β loc χ) → ∀ x, Lead (fun ξ => z (χ.comp φ * ξ.comp l) _ x) m (f χ x) := by
  induction m using Nat.strong_induction_on with | _ m ih
  suffices ∀ χ : Chars G C, NoColl (blk β loc χ) → ∃ f : Multi (blk β loc χ), ∀ x, Lead (fun ξ => z (χ.comp φ * ξ.comp l) _ x) m (f x) by
    choose! f hf using this; exact ⟨f, hf⟩
  intro χ o
  have hol : NoColl (blk β loc χ) → ∀ x : Position (blk β loc χ), Hol fun ξ : Disc p C => z (χ.comp φ * ξ.comp l) _ x := by
    rw [blk_eq (ψ := χ.comp φ) (loc' := loc') fun v u => congrArg χ (hφ v u).symm]
    exact fun o x => (an.fibre d.odd _ o hl x).1
  choose v hv using fun x => Lead.next (m := m) (hol o x _ Disc.affinoid) fun k lt => by
    have low := h.mono fun χ h x i => (h x i).choose_spec.lower lt
    obtain ⟨f, hf⟩ := ih k lt (low.mono fun χ h x i => ⟨_, h x i⟩)
    exact (isReg_lead an d hφ hl hf).eq_zero d (low.mono fun χ h o x i => (hf χ o x).unique (h x i)) o x ▸ hf χ o x
  refine ⟨⟨v, fun x a y y' => (hv _).unique ?_, fun x a c y => (hv _).unique ?_⟩, hv⟩
  · simp only [MultilinearMap.map_update_add]; exact (hv _).add (hv _)
  · simp only [MultilinearMap.map_update_smul]; exact (Lead.const c).mul (hv _)
end

variable {Λ I : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {ι : Λ →+* A}
  {u : Finset I → ∀ χ : Chars G C, Position (blk β loc χ) → A} {κ κ' : FractionRing (E.𝔸 Λ)}

variable (B t ι u κ f) in
structure Piece : Prop where
  point : IsPoint ι
  reg : IsReg f
  out : ∃ θ : E.𝔸 Λ, θ.IsOver ∧ algebraMap _ _ θ = κ ∧
    ∀ᶠ i in atTop, ∀ᶠ χ in E.near C, NoColl (blk β loc χ) → ∀ x, InHalf B t x → f χ x = u i χ x * E.val ι θ χ

theorem isOver_smul (e : Iwasawa Λ G) {θ : E.𝔸 Λ} (h : θ.IsOver) : (e • θ).IsOver := (Bdry.dagger (E.I Λ) (E.T Λ)).smul_mem h e

theorem val_smul (hι : IsPoint ι) (e : Iwasawa Λ G) {θ : E.𝔸 Λ} (h : θ.IsOver) :
    ∀ᶠ χ in E.near C, E.val ι (e • θ) χ = ev ι e χ * E.val ι θ χ := by
  filter_upwards [E.val_mul hι ((Bdry.dagger (E.I Λ) (E.T Λ)).algebraMap_mem e) h, E.val_algebraMap hι] with χ a b
  rw [Algebra.smul_def, a, b]

namespace Piece
theorem add (h : Piece B t f ι u κ) (k : Piece B t f' ι u κ') : Piece B t (f + f') ι u (κ + κ') := by
  obtain ⟨⟨pt, r, θ, a, rfl, b⟩, -, r', θ', a', rfl, b'⟩ := And.intro h k
  refine ⟨pt, r.add r', θ + θ', (Bdry.dagger (E.I Λ) (E.T Λ)).add_mem a a', map_add .., (b.and b').mono fun i b => ?_⟩
  filter_upwards [b.1, b.2, E.val_add pt a a'] with χ b b' e o x i
  rw [e, mul_add, ← b o x i, ← b' o x i]; rfl

theorem smul (h : Piece B t f ι u κ) (e : Iwasawa Λ G) : Piece B t (fun χ => ev ι e χ • f χ) ι u (e • κ) := by
  obtain ⟨pt, r, θ, a, rfl, b⟩ := h
  refine ⟨pt, r.smul (pt.hol_ev e), _, isOver_smul e a, algebraMap.coe_smul .., b.mono fun i b => ?_⟩
  filter_upwards [b, val_smul pt e a] with χ b e o x i
  rw [e, mul_left_comm, ← b o x i]; rfl

theorem sum {J : Type} {s : Finset J} (ne : s.Nonempty) {κ : J → FractionRing (E.𝔸 Λ)} {f : J → ∀ χ : Chars G C, Multi (blk β loc χ)}
    (h : ∀ j, Piece B t (f j) ι u (κ j)) : Piece B t (∑ j ∈ s, f j) ι u (∑ j ∈ s, κ j) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton j => simpa using h j
  | cons j _ _ _ ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem unique (h : Piece B t f ι u κ) (k : Piece B t f' ι u κ') (e : κ = κ') (d : Dense C β loc E) {χ} (o : NoColl (blk β loc χ)) (x) :
    f χ x = f' χ x := by
  obtain ⟨⟨pt, r, θ, a, rfl, b⟩, -, r', θ', a', rfl, b'⟩ := And.intro h k
  obtain rfl := IsFractionRing.injective _ _ e
  obtain ⟨i, b, b'⟩ := (b.and b').exists
  simpa [add_neg_eq_zero] using (r.add (r'.smul (.const (-1)))).eq_zero (B := B) (t := t) d
    ((b.and b').mono fun χ b o x i => by simp [b.1 o x i, b.2 o x i]) o x
end Piece

end ArtinSoluble.L.Crys.Kur
