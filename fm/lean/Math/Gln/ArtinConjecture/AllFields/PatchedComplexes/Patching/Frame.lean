import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Transfer
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Compression
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Defs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinAllFields.CyclicPatchedModules

section
variable {I Λ : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] (x : (∀ i, A i) →+* Λ) {E X : ∀ i, CyclicPatchedModules.Cx (A i)} {r p : ℕ} {g : ℤ}
  (Φ : ∀ i, Frame r (E i) (X i)) {u : Fin (r + 1) → ∀ i, A i}

def patchedFrame : Frame r (pat x E) (pat x X) := (FrameProduct.frame Φ).coeff (OperatorCalculus.tens x)

def patchedOperator : (∀ i, (Φ i).FrameOperator) →* (patchedFrame x Φ).FrameOperator := (Frame.FrameOperator.coeffHom (OperatorCalculus.tens x)).comp (FrameProduct.opHom Φ)

variable {x Φ} {f : ∀ i, (Φ i).FrameOperator}

theorem patchedOperator_X {a : ∀ i, X i ⟶ X i} (h : ∀ i, (f i).onX = a i) : (patchedOperator x Φ f).onX = patchedMap x a := congrArg (patchedMap x) (funext h)

theorem patchedOperator_E {a : ∀ i, E i ⟶ E i} (h : ∀ i, (f i).onE = a i) : (patchedOperator x Φ f).onE = patchedMap x a := congrArg (patchedMap x) (funext h)

theorem patchedFrame_split {s} (h : ∀ i, IsSplit ((Φ i).incl s) (Φ i).proj) : IsSplit ((patchedFrame x Φ).incl s) (patchedFrame x Φ).proj := isSplit_patchedMap h

theorem patchedOperator_bdry (h : ∀ i, (f i).IsBdry (u · i) g) : (patchedOperator x Φ f).IsBdry (x ∘ u) g := (FrameProduct.isBdry h).coeff (OperatorCalculus.tens x)

theorem patchedOperator_zeta (h : ∀ i, (f i).IsZeta p (u · i) g) : (patchedOperator x Φ f).IsZeta p (x ∘ u) g := (FrameProduct.isZeta h).coeff (OperatorCalculus.tens x)

theorem patchedOperator_polar {L : Type} (z : L → ∀ i, (Φ i).FrameOperator) {l l' b} {m : List L} (h : ∀ i, (z l i * (m.map (z · i)).prod * z l' i).IsPolar p (u · i) g b) :
    (patchedOperator x Φ (z l) * (m.map fun l => patchedOperator x Φ (z l)).prod * patchedOperator x Φ (z l')).IsPolar p (x ∘ u) g b := by
  have : (patchedOperator x Φ (z l * (m.map z).prod * z l')).IsPolar p (x ∘ u) g b :=
    (FrameProduct.isPolar (u := u) (f := z l * (m.map z).prod * z l') fun i => by
      rw [Pi.mul_apply, Pi.mul_apply, Pi.list_prod_apply, List.map_map]; exact h i).coeff (OperatorCalculus.tens x)
  rwa [map_mul, map_mul, map_list_prod, List.map_map] at this

variable [IsLocalRing Λ] [IsNoetherianRing Λ] {𝒰 : Ultrafilter I}

theorem IsLim.bdry (k : IsLim 𝒰 x) {a : ∀ i, X i ⟶ X i} {b : ∀ i, E i ⟶ E i}
    (h : ∀ᶠ i in 𝒰, ∃ f : (Φ i).FrameOperator, f.IsBdry (u · i) g ∧ f.onX = a i ∧ f.onE = b i) {a' b'} (ha : a' = patchedMap x a) (hb : b' = patchedMap x b) :
    ∃ f : (patchedFrame x Φ).FrameOperator, f.IsBdry (x ∘ u) g ∧ f.onX = a' ∧ f.onE = b' := by
  have : ∀ i, Nonempty {f : (Φ i).FrameOperator // f.IsBdry (u · i) g} := fun _ => ⟨1, by constructor <;> apply CyclicPatchedModules.Inter.one⟩
  obtain ⟨f, e⟩ := Filter.skolem.1 (h.mono (q := fun i => ∃ f : {f : (Φ i).FrameOperator // f.IsBdry (u · i) g}, f.1.onX = a i ∧ f.1.onE = b i)
    fun _ ⟨f, m, e⟩ => ⟨⟨f, m⟩, e⟩)
  subst ha hb
  exact ⟨_, patchedOperator_bdry fun i => (f i).2, (patchedOperator_X fun _ => rfl).trans (k.map_congr (e.mono fun _ e => e.1)),
    (patchedOperator_E fun _ => rfl).trans (k.map_congr (e.mono fun _ e => e.2))⟩

theorem IsLim.laws (k : IsLim 𝒰 x) {Z : ∀ i, Bool → (E i ⟶ E i)} {dZ : ∀ i, Fin (r + 1) → (E i ⟶ E i)}
    (h : ∀ i, (Φ i).Laws p (u · i) g (Z i) (dZ i)) {Z' : Bool → _} {dZ' : Fin (r + 1) → _} (e : ∀ s, Z' s = patchedMap x (Z · s))
    (e' : ∀ a, dZ' a = patchedMap x (dZ · a)) : (patchedFrame x Φ).Laws p (x ∘ u) g Z' dZ' := by
  rw [funext e, funext e']
  refine ((FrameProduct.laws h).pre.coeff (OperatorCalculus.tens x)).laws fun a => ?_
  have et : PEtale p x := letI := x.toAlgebra; haveI : Algebra.FormallyEtale (∀ i, A i) Λ := k.formallyEtale; .of_formallyEtale
  obtain ⟨D, v, d⟩ := (FrameProduct.laws h).deriv a
  obtain ⟨D', e⟩ := Frame.exists_derivation et D (map_span_prime_sup_parameterIdeal x p u).le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  refine ⟨D', fun b => ?_, d.tens x (map_span_prime_sup_parameterIdeal x p u).le e⟩
  rw [Function.comp_apply, e (u b) (if a = b then 1 else 0) (by rw [v]; split_ifs <;> simp)]
  split_ifs <;> simp

end

open ArtinAllFields.Cx Zeta
variable {p n r : ℕ} [Fact p.Prime] {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] {X : Side p K} (κ : X.KroneckerData A)
  (S : Set (Pl K)) (g : ℤ) (χ : (Af K)ˣ →* Aˣ) (u : Fin (r + 1) → A) (ψ : Fin (r + 1) → Chr p K) (b : Bool) (c : A) (bound : ℤ → ℕ)
  {E Y : CyclicPatchedModules.Cx A} (oE : Ops K E) (oY : Ops K Y)

structure Framing where
  Φ : Frame r E Y
  split : IsSplit (Φ.incl false) Φ.proj
  laws : Φ.Laws p u g (fun s => oE.Z S fun x => (if s = b then (eps p .univ A x : A) else 1) * χ x⁻¹)
    fun a => oE.Z S fun x => ((ψ a x).toAdd.val : A) * χ x⁻¹
  z : ((Af K)ˣ → A) → Φ.FrameOperator
  zeta : ∀ la, IsClassFn S la → (z la).IsZeta p u g ∧ (z la).onX = oY.Z S la ∧ (z la).onE = oE.Z S (down κ S χ la)
  polar : ∀ la la' (m : List ((Af K)ˣ → A)), StKills (p := p) S χ (spanPSupIU p u) la → StKills (p := p) S χ (spanPSupIU p u) la' → (∀ x ∈ m, IsClassFn S x) →
    (z la * (m.map z).prod * z la').IsPolar p u g bound
  twist : ∀ T, IsLev p T → S ⊆ T → ∀ la, IsClassFn T la → ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = oY.Z T la ∧ f.onE = c • oE.Z T (down κ T χ la)
  hecke : ∀ v ∉ S, ∀ i, ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = oY.T v (i + 1) ∧ f.onE = oE.T v (i + 1) - (χ (unif v) : A) • oE.T v i

variable {κ S g χ u ψ b c bound oE oY}

theorem Framing.of_framed (h : Framed κ S n χ u ψ b c bound oE oY) (e : (ArtinAllFields.Cx.deg K * n : ℕ) = g) :
    Nonempty (Framing κ S g χ u ψ b c bound oE oY) := by
  subst e
  obtain ⟨Φ, a, b, ⟨z, c, d⟩, e, f⟩ := h
  exact ⟨Φ, a, b, z, c, d, e, f⟩

open ZeroObject in
theorem Framing.nonempty_framing_unit_ideal : Nonempty (Framing κ S g χ 1 ψ b c bound oE oY) := by
  have t : ParameterIdeal (1 : Fin (r + 1) → A) = ⊤ := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, rfl⟩)
  have t' : spanPSupIU p (1 : Fin (r + 1) → A) = ⊤ := by rw [spanPSupIU, t, sup_top_eq]
  have nl : ∀ {X Y : CyclicPatchedModules.Cx A} n (f : CyclicPatchedModules.Mat X Y), Null ⊤ n f := by simp [Null]
  have ch : ∀ {X Y : CyclicPatchedModules.Cx A} n (f : CyclicPatchedModules.Mat X Y), IsChainMapMod ⊤ n f := by simp [IsChainMapMod]
  let Φ : Frame r E Y := ⟨Y, fun _ => 0, fun _ => 0, 𝟙 _, fun _ => 0, 0, 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩
  have bd : ∀ f : Φ.FrameOperator, f.IsBdry 1 g := fun _ => by constructor <;> rw [t] <;> apply nl
  refine ⟨Φ, ⟨by simp [Φ], fun i => ⟨0, 𝟙 _, ((HomologicalComplex.eval _ _ i).map_isZero (Limits.isZero_zero (CyclicPatchedModules.Cx A))).eq_of_src _ _,
    by simp [Φ], by simp [Φ]⟩⟩, ?_, fun la => ⟨oE.Z S (down κ S χ la), oY.Z S la, oY.Z S la, fun _ => 0⟩, fun _ _ => ⟨?_, rfl, rfl⟩,
    fun _ _ _ _ _ _ => ?_, fun _ _ _ _ _ => ⟨⟨_, _, 0, 0⟩, bd _, rfl, rfl⟩, fun _ _ _ => ⟨⟨_, _, 0, 0⟩, bd _, rfl, rfl⟩⟩
  · constructor
    case deriv =>
      rw [t']
      have : ∀ i, Subsingleton (Y.X i ⧸ (⊤ : Ideal A) • (⊤ : Submodule A (Y.X i))) := by simp
      exact fun _ => ⟨0, fun _ => Subsingleton.elim _ _, 0, fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
    case units =>
      intro _
      rw [show 𝟙 (Φ.B true) = (0 : A) • 𝟙 _ from (Limits.isZero_zero (CyclicPatchedModules.Cx A)).eq_of_src _ _, mat_smul, zero_smul, smul_zero]; exact .zero
    all_goals simp only [t, t', nl, ch, implies_true, and_self, exists_const]
  · constructor
    case incl | proj => simp [Φ]
    all_goals simp only [t, t', CyclicPatchedModules.Inter, nl, implies_true, and_true, show ∃ c : A, IsUnit c from ⟨1, isUnit_one⟩]
  · constructor <;> simp only [t', nl, ch, implies_true, and_self, exists_const]

end ArtinAllFields.Pat
