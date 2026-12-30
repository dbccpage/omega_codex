import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Iwasawa
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Torelli
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter Module

variable {p g r : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] {X : Curve p (PadicAlgCl p) P} {t : Character p P} {β : MulAut P}

namespace Torelli

theorem exists_ne_of_hasGram {G k : Type} [Group G] [Field k] {φ : G → k} {d : ℕ} {N : Subgroup G}
    (h : HasGram φ d N) (hd : 1 < d) (c : k) : ∃ n : N, φ n ≠ c := by
  obtain ⟨n, hn, det⟩ := h
  contrapose! det with const
  have := Fin.nontrivial_iff_two_le.2 (Nat.one_lt_pow two_ne_zero hd)
  obtain ⟨i, j, ne⟩ := exists_pair_ne (Fin (d ^ 2))
  exact Matrix.det_zero_of_row_eq ne <| funext fun l =>
    (const ⟨_, N.mul_mem (hn i) (hn l)⟩).trans (const ⟨_, N.mul_mem (hn j) (hn l)⟩).symm

theorem exists_iwasawa (magnus : MagnusTrace p P g) (n : part X) :
    ∃ f : Character p P → PadicAlgCl p, IsIwasawa f ∧ f 1 = (2 * g - 2 : ℕ) ^ 2 - 1 ∧
      ∀ t : Character p P, IsOpen (t.ker : Set P) → t ≠ 1 → f t = adjoint (memberTrace t) n.1 := by
  choose f hf one eq using fun n : part X => magnus n (continuous_part n) n.2.2
  exact ⟨_, ((hf n).mul (hf n⁻¹)).sub isIwasawa_one, by simp only [one, sq],
    fun t ht ne => by simp only [eq _ t ht ne, adjoint, Subgroup.coe_inv]⟩

theorem eventually_hasGram (monsky : Monsky p P) (magnus : MagnusTrace p P g)
    (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1) {d : ℕ}
    (h : HasGram (adjoint (memberTrace t)) d (torelli X)) :
    ∀ᶠ s in generic p P, s ≠ 1 → HasGram (adjoint (memberTrace s)) d (torelli X) := by
  obtain ⟨n, hn, det⟩ := h
  choose f hf _ eq using fun i j => exists_iwasawa magnus ⟨_, (part X).mul_mem (hn i) (hn j)⟩
  filter_upwards [monsky _ t (.det (M := fun s => .of fun i j => f i j s) hf) ht
    (by simpa only [eq _ _ t ht ne] using det), eventually_isOpen_ker] with s det hs ne
  exact ⟨n, hn, by simpa only [eq _ _ s hs ne] using det⟩

theorem fixesCharacter (ht : IsOpen (t.ker : Set P)) (n : part X) : FixesCharacter t n.1 :=
  ⟨continuous_part n, fun y => apply_eq_of_fixesClass (n.2.2 y) t (t.ker.isClosed_of_isOpen ht)⟩

variable (X) in
@[simps] def representation (ht : IsOpen (t.ker : Set P)) (b : Basis (Fin r) (PadicAlgCl p) (Member t)) :
    part X →* Matrix (Fin r) (Fin r) (PadicAlgCl p) where
  toFun n := LinearMap.toMatrix b b (memberAction t n)
  map_one' := by simp
  map_mul' m n := by
    rw [Subgroup.coe_mul, memberAction_mul (fixesCharacter ht m) (fixesCharacter ht n),
      LinearMap.toMatrix_mul]

theorem adjoint_representation (ht : IsOpen (t.ker : Set P))
    (b : Basis (Fin r) (PadicAlgCl p) (Member t)) (n : part X) :
    adjoint (fun m => (representation X ht b m).trace) n = adjoint (memberTrace t) n.1 := by
  simp only [adjoint, memberTrace, LinearMap.trace_eq_matrix_trace _ b, representation_apply,
    Subgroup.coe_inv]

variable [CompactSpace P] [TotallyDisconnectedSpace P]

theorem exists_basis_conj (hβ : Continuous β) (b : Basis (Fin r) (PadicAlgCl p) (Member t)) :
    ∃ b' : Basis (Fin r) (PadicAlgCl p) (Member (t.comp β⁻¹.toMonoidHom)), ∀ α,
      LinearMap.toMatrix b' b' (memberAction _ α) =
        LinearMap.toMatrix b b (memberAction t (β⁻¹ * α * β)) := by
  have h (x : P) : t.comp β⁻¹.toMonoidHom (continuousAut β hβ x) = t x := by simp
  refine ⟨b.map (memberEquiv _ h), fun α => ?_⟩
  ext i j
  simp only [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply]
  rw [← memberEquiv_memberAction _ h (β := β⁻¹ * α * β) (by simp), LinearEquiv.symm_apply_apply]

section clifford
variable (clifford : Clifford) (hX : IsDeep X g) (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1)
  (gram : HasGram (adjoint (memberTrace t)) ((2 * g - 2) ^ 2 - 1) (torelli X))
  (b : Basis (Fin r) (PadicAlgCl p) (Member t))
include clifford hX ht ne gram

theorem exists_clifford {q : (PadicAlgCl p ≃+* PadicAlgCl p) → Prop} (h : ∀ᶠ σ in localGalois p, q σ) :
    ∃ H : Set (part X), (∀ n ∈ H, ∃ σ, q σ ∧ X.aut σ = n) ∧
      Submodule.span (PadicAlgCl p) (representation X ht b '' H) = ⊤ ∧
      Count.IsFull (𝓟 H) (representation X ht b) ∧
      ∀ ρ : part X →* Matrix (Fin r) (Fin r) (PadicAlgCl p),
        Count.IsLinked (𝓟 H) (representation X ht b) ρ →
          adjoint (fun n => (representation X ht b n).trace) = adjoint fun n => (ρ n).trace := by
  obtain ⟨H, _, _, power, cover⟩ := exists_subgroup X hX.surface h
  obtain rfl : r = 2 * g - 2 := by
    rw [← hX.surface.finrank_member ht ne, finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨n, hn, det⟩ := gram
  have := hX.six_le
  refine ⟨H, cover, clifford p _ _ _ H _ hp.out (hX.dvd.trans ⟨2, by omega⟩) (by omega) power
    ⟨fun i => ⟨n i, hn i⟩, fun _ => trivial, ?_⟩⟩
  simp only [adjoint_representation]
  exact det

theorem actsIrreducibly : ActsIrreducibly t (localGalois p) X.aut := fun S hS => by
  have := hX.surface.finiteDimensional_cohomology ht
  let b := finBasis (PadicAlgCl p) (Member t)
  obtain ⟨H, cover, span, -⟩ := exists_clifford clifford hX ht ne gram b (q := (· ∈ S)) hS
  rw [← Submodule.map_eq_top_iff (e := LinearMap.toMatrix b b), Submodule.map_span]
  refine eq_top_mono (Submodule.span_mono (Set.image_subset_iff.2 fun n hn => ?_)) span
  obtain ⟨σ, hσ, e⟩ := cover n hn
  exact ⟨memberAction t n, ⟨σ, hσ, congrArg _ e⟩, rfl⟩

theorem isFull : Count.IsFull (localGalois p) (memberMatrix X b) := fun U hU h => by
  obtain ⟨H, cover, -, full, -⟩ := exists_clifford clifford hX ht ne gram b h
  refine full U hU (eventually_principal.2 fun n hn => ?_)
  obtain ⟨σ, hσ, e⟩ := cover n hn
  rwa [representation_apply, ← e]

theorem adjoint_eq_of_isLinked {τ : PadicAlgCl p ≃+* PadicAlgCl p} (hτ : τ ∈ X.galois) {i : ℕ}
    (h : Count.IsLinked (localGalois p) (memberMatrix X b) (Count.shift τ i (memberMatrix X b)))
    (n : part X) : adjoint (memberTrace t) n.1 =
      adjoint (memberTrace (t.comp (X.aut (τ ^ i))⁻¹.toMonoidHom)) n.1 := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨b', hb'⟩ := exists_basis_conj (X.continuous_aut (τ ^ i)) b
  have ht' : IsOpen ((t.comp (X.aut (τ ^ i))⁻¹.toMonoidHom).ker : Set P) :=
    ht.preimage (continuous_mulAut_inv (X.continuous_aut _))
  obtain ⟨H, cover, -, -, linked⟩ :=
    exists_clifford clifford hX ht ne gram b (hf.and (eventually_mem_galois X))
  rw [← adjoint_representation ht b, ← adjoint_representation ht' b']
  refine congrFun (linked _ ⟨f, eventually_principal.2 fun m hm => ?_⟩) n
  obtain ⟨σ, ⟨h, hσ⟩, e⟩ := cover m hm
  have hτ := pow_mem hτ i
  rwa [representation_apply, representation_apply, hb', ← e, ← X.aut_inv hτ,
    ← X.aut_mul (inv_mem hτ) hσ, ← X.aut_mul (mul_mem (inv_mem hτ) hσ) hτ]

end clifford

theorem frequently_infinite_orbit (tate : TateInertia p) (support : InvariantSupport p P)
    (hP : IsProSurfaceGroup p g P) (ht : IsOpen (t.ker : Set P))
    (weight : ∀ y, (∀ m, IsWeightOne X m → m y = 0) → t y = 1) {f : Character p P → PadicAlgCl p}
    (hf : IsIwasawa f) (ne : f t ≠ f 1) :
    ∃ᶠ τ in localGalois p, IsInertial τ ∧ ∀ i > 0, ∃ s : Character p P, IsOpen (s.ker : Set P) ∧
      f (s.comp (X.aut τ ^ i).toMonoidHom) ≠ f s := by
  contrapose! ne with finite
  obtain ⟨S, hS, h⟩ := (finite.and (eventually_comp_aut_eq X hP)).exists_mem
  refine support f t (X.aut '' {σ ∈ S | IsInertial σ}) hf ht
    (Set.forall_mem_image.2 fun σ _ => X.continuous_aut σ)
    (Set.forall_mem_image.2 fun σ hσ => (h σ hσ.1).2)
    (Set.forall_mem_image.2 fun σ hσ => (h σ hσ.1).1 hσ.2)
    fun y hy => weight y fun m ⟨cont, add, twist⟩ => tate _ ?_
  filter_upwards [hS, twist] with σ hσ twist inertial
  have : m (X.aut σ y) = m y := apply_eq_of_fixesClass (hy _ ⟨σ, ⟨hσ, inertial⟩, rfl⟩)
    (.mk' (fun x => Multiplicative.ofAdd (m x)) add) (isClosed_eq (X := ℂ_[p]) cont continuous_const)
  simpa only [this] using twist y

theorem eventually_ne_comp (monsky : Monsky p P) {f : Character p P → PadicAlgCl p} (hf : IsIwasawa f)
    (hβ : Continuous β) (ht : IsOpen (t.ker : Set P)) (ne : f (t.comp β.toMonoidHom) ≠ f t) :
    ∀ᶠ s in generic p P, f s ≠ f (s.comp β⁻¹.toMonoidHom) := by
  have : (t.comp β.toMonoidHom).comp β⁻¹.toMonoidHom = t := MonoidHom.ext fun _ => by simp
  simpa only [sub_ne_zero] using monsky _ (t.comp β.toMonoidHom)
    (hf.sub (hf.comp (continuous_mulAut_inv hβ))) (ht.preimage hβ) (by rwa [this, sub_ne_zero])

end Torelli

open Torelli in
theorem hasBigMonodromy_of_steps [CompactSpace P] [TotallyDisconnectedSpace P] (hX : IsDeep X g)
    (tate : TateInertia p) (monsky : Monsky p P) (support : InvariantSupport p P)
    (magnus : MagnusTrace p P g) (clifford : Clifford) (big : BigAtCharacter X g) :
    HasBigMonodromy X := by
  obtain ⟨t₀, ht₀, ne₀, weight, gram₀⟩ := big
  have hg := hX.six_le
  have good : ∀ᶠ t in generic p P, IsOpen (t.ker : Set P) ∧ t ≠ 1 ∧
      HasGram (adjoint (memberTrace t)) ((2 * g - 2) ^ 2 - 1) (torelli X) := by
    filter_upwards [eventually_isOpen_ker, hX.surface.eventually_ne_one (by omega),
      eventually_hasGram monsky magnus ht₀ ne₀ gram₀] with t ht ne gram using ⟨ht, ne, gram ne⟩
  refine ⟨good.mono fun t ⟨ht, ne, gram⟩ => actsIrreducibly clifford hX ht ne gram,
    good.mono fun t ⟨ht, ne, gram⟩ _ => isFull clifford hX ht ne gram, ?_⟩
  have := Nat.le_self_pow two_ne_zero (2 * g - 2)
  obtain ⟨n, hn⟩ := exists_ne_of_hasGram (N := part X) gram₀ (by omega) ((2 * g - 2 : ℕ) ^ 2 - 1)
  obtain ⟨f, hf, one, eq⟩ := exists_iwasawa magnus n
  rw [← one, ← eq t₀ ht₀ ne₀] at hn
  refine ((frequently_infinite_orbit tate support hX.surface ht₀ weight hf hn).and_eventually
    (eventually_mem_galois X)).mono fun τ ⟨⟨inertial, moves⟩, hτ⟩ => ⟨inertial, fun i hi => ?_⟩
  obtain ⟨s, hs, moves⟩ := moves i hi
  rw [← show X.aut (τ ^ i) = X.aut τ ^ i from X.autHom.map_pow ⟨τ, hτ⟩ i] at moves
  have cont := X.continuous_aut (τ ^ i)
  filter_upwards [good, (tendsto_generic_comp (continuousAut _ cont).symm).eventually good,
    eventually_ne_comp monsky hf cont hs moves] with t ⟨ht, ne, gram⟩ ⟨ht', ne', _⟩ moved r b linked
  exact moved <| (eq t ht ne).trans <|
    (adjoint_eq_of_isLinked clifford hX ht ne gram b hτ linked n).trans (eq _ ht' ne').symm

end MainClauses.AnabelianReciprocity.ProP.Density
