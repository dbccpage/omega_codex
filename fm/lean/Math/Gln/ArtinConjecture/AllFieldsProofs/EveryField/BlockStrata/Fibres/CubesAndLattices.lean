import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.FibreSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical ArtinAllFields.Kron.EulerLocalisation
open Filter Topology
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.FibreCubesAndLattices
open ArtinAllFields ArtinAllFields.Ch ArtinAllFields.Cx

section generic
variable {N V V' B C : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup B] [AddCommGroup C]

theorem map_ω (f : B →+ C) (v : V) (ts : List N) (c : List V → B) :
    f (Kron.EulerLocalisation.ω v ts c) = Kron.EulerLocalisation.ω v ts fun s => f (c s) := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih =>
    rw [Kron.EulerLocalisation.ω_cons, Kron.EulerLocalisation.ω_cons, ih]
    exact congrArg _ (funext fun s => ArtinSoluble.Z.K.map_prism f _ _ c s)

theorem ω_pull {g : V → V} {q : N → N} (h : ∀ t v, g (t +ᵥ v) = q t +ᵥ g v) (v : V) (ts : List N) (c : List V → B) :
    Kron.EulerLocalisation.ω v ts (Kron.EulerLocalisation.pull g c) = Kron.EulerLocalisation.ω (g v) (ts.map q) c := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih => rw [Kron.EulerLocalisation.ω_cons, ← Kron.EulerLocalisation.pull_ι (h t) c, ih, List.map_cons, Kron.EulerLocalisation.ω_cons]

theorem ω_mem_of_edges {L : AddSubgroup N} {H : AddSubgroup B} {J : Type} (e : J → N) (he : ∀ j, e j ∈ L) (v : V) {c : List V → B}
    (hc : c ∈ Kron.EulerLocalisation.Z V B L) (key : ∀ ws : List J, Kron.EulerLocalisation.ω v (ws.map e) c ∈ H) {ts : List N}
    (m : ∀ t ∈ ts, t ∈ AddSubgroup.closure (Set.range e)) : Kron.EulerLocalisation.ω v ts c ∈ H := by
  induction ts generalizing c with
  | nil => simpa using key []
  | cons t ts ih =>
    rw [List.forall_mem_cons] at m
    have le : AddSubgroup.closure (Set.range e) ≤ L := (AddSubgroup.closure_le _).2 (by rintro _ ⟨j, rfl⟩; exact he j)
    obtain ⟨G, hG⟩ := Kron.EulerLocalisation.exists_edges v hc (fun t k => le (m.2 t k)) H
    refine ((hG t).1 ((AddSubgroup.closure_le G).2 ?_ m.1)).2
    rintro _ ⟨j, rfl⟩
    exact (hG _).2 ⟨he j, ih (Kron.EulerLocalisation.ι_mem hc (he j)) (fun ws => key (j :: ws)) m.2⟩

theorem card_le_closure {p : ℕ} [Fact p.Prime] (hB : ∀ b : B, p • b = 0) {J : Type} [Fintype J] (f : J → B) (F : Finset B)
    (hF : ∀ b ∈ F, b ∈ AddSubgroup.closure (Set.range f)) : F.card ≤ p ^ Fintype.card J := by
  let := AddCommGroup.zmodModule hB
  let g : (J → ZMod p) →+ B := (Fintype.linearCombination (ZMod p) f).toAddMonoidHom
  have le : AddSubgroup.closure (Set.range f) ≤ g.range :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by simp [g]⟩)
  calc F.card ≤ (Finset.univ.image g).card := Finset.card_le_card fun b m => by
        obtain ⟨x, hx⟩ := le (hF b m)
        exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩
    _ ≤ Fintype.card (J → ZMod p) := Finset.card_image_le
    _ = p ^ Fintype.card J := by simp

theorem ofMul_mem_closure {G : Type} [CommGroup G] {A : Set G} {x : G} (h : x ∈ Subgroup.closure A) :
    Additive.ofMul x ∈ AddSubgroup.closure (Additive.ofMul '' A) := by
  induction h using Subgroup.closure_induction with
  | mem x m => exact AddSubgroup.subset_closure ⟨x, m, rfl⟩
  | one => exact zero_mem _
  | mul x y _ _ a b => exact add_mem a b
  | inv x _ a => exact neg_mem a

end generic

section lattices
variable {Q : Type} [AddCommGroup Q] [TopologicalSpace Q]

abbrev CompactOpenOverlattice (Λ : AddSubgroup Q) : Type := {U : AddSubgroup Q // IsOpen (U : Set Q) ∧ IsCompact (U : Set Q) ∧ Λ ≤ U}

variable [NonarchimedeanAddGroup Q] [T2Space Q] {Λ : AddSubgroup Q}

def CompactOpenOverlattice.inf (U U' : CompactOpenOverlattice Λ) : CompactOpenOverlattice Λ :=
  ⟨U.1 ⊓ U'.1, U.2.1.inter U'.2.1, U.2.2.1.inter U'.2.2.1, le_inf U.2.2.2 U'.2.2.2⟩

instance : IsCodirectedOrder (CompactOpenOverlattice Λ) := ⟨fun U U' => ⟨U.inf U', (inf_le_left : U.1 ⊓ U'.1 ≤ U.1), (inf_le_right : U.1 ⊓ U'.1 ≤ U'.1)⟩⟩

omit [T2Space Q] in
theorem exists_flat [LocallyCompactSpace Q] (cpt : IsCompact (Λ : Set Q)) {P : AddSubgroup Q} (hP : (P : Set Q) ∈ 𝓝 0) (le : Λ ≤ P) :
    ∃ U : CompactOpenOverlattice Λ, U.1 ≤ P := by
  obtain ⟨C, c1, c2, c3⟩ := local_compact_nhds hP
  obtain ⟨L, hL⟩ := NonarchimedeanAddGroup.is_nonarchimedean C c1
  have lc : IsCompact (L : Set Q) := c3.of_isClosed_subset L.isClosed hL
  refine ⟨⟨L.toAddSubgroup ⊔ Λ, AddSubgroup.isOpen_mono le_sup_left L.isOpen, ?_, le_sup_right⟩, sup_le (hL.trans c2) le⟩
  rw [AddSubgroup.add_normal]
  exact lc.add cpt

omit [T2Space Q] in
theorem exists_per [LocallyCompactSpace Q] (cpt : IsCompact (Λ : Set Q)) {R W₀ : Type} [CommRing R] [AddCommGroup W₀] [Module R W₀]
    {φ : Q → W₀} (m : φ ∈ fibSub R Λ W₀) : ∃ U : CompactOpenOverlattice Λ, ∀ u ∈ U.1, ∀ x, φ (x + u) = φ x := by
  obtain ⟨⟨lc, cs, -⟩, inv⟩ := m
  let P : AddSubgroup Q :=
    { carrier := {u | ∀ x, φ (x + u) = φ x}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha x => by simpa using (ha (x + -a)).symm }
  have nh : (P : Set Q) ∈ 𝓝 0 := by
    have e : ∀ᶠ u in 𝓝 (0 : Q), ∀ y ∈ tsupport φ, φ (y + u) = φ y := cs.isCompact.eventually_forall_of_forall_eventually fun y _ => by
      have h1 : Tendsto (fun z : Q × Q => z.2 + z.1) (𝓝 (0, y)) (𝓝 y) := (continuous_snd.add continuous_fst).tendsto' _ _ (by simp)
      have h2 : Tendsto (fun z : Q × Q => z.2) (𝓝 (0, y)) (𝓝 y) := continuous_snd.tendsto' _ _ rfl
      have h := (IsLocallyConstant.iff_eventually_eq φ).1 lc y
      filter_upwards [h1.eventually h, h2.eventually h] with z a b
      rw [a, b]
    have e' : ∀ᶠ u in 𝓝 (0 : Q), ∀ y ∈ tsupport φ, φ (y + -u) = φ y := (continuous_neg.tendsto' 0 0 neg_zero).eventually e
    filter_upwards [e, e'] with u a b x
    by_cases k : x ∈ tsupport φ
    · exact a x k
    by_cases k' : x + u ∈ tsupport φ
    · simpa using (b _ k').symm
    · rw [image_eq_zero_of_notMem_tsupport k, image_eq_zero_of_notMem_tsupport k']
  obtain ⟨U, hU⟩ := exists_flat cpt nh fun l hl => inv l hl
  exact ⟨U, fun u hu => hU hu⟩

variable {R W₀ : Type} [CommRing R] [AddCommGroup W₀] [Module R W₀]

def bx (U : CompactOpenOverlattice Λ) (ξ : Q ⧸ U.1) : W₀ →ₗ[R] fibSub R Λ W₀ :=
  LinearMap.codRestrict _ (LinearMap.pi fun x => if (x : Q ⧸ U.1) = ξ then LinearMap.id else 0) fun w => by
    have := QuotientAddGroup.discreteTopology U.2.1
    have e : (LinearMap.pi fun x : Q => if (x : Q ⧸ U.1) = ξ then (LinearMap.id : W₀ →ₗ[R] W₀) else 0) w =
        (fun η => if η = ξ then w else 0) ∘ QuotientAddGroup.mk := by
      funext x; by_cases h : (x : Q ⧸ U.1) = ξ <;> simp [h]
    rw [e]
    refine ⟨⟨(IsLocallyConstant.of_discrete _).comp_continuous QuotientAddGroup.continuous_mk, ?_, Set.subset_univ _⟩, fun l hl x => ?_⟩
    · refine HasCompactSupport.intro (U.2.2.1.image (continuous_const_add ξ.out)) fun x hx => ?_
      refine if_neg fun h => hx ⟨-ξ.out + x, ?_, by simp⟩
      exact QuotientAddGroup.eq.1 ((Quotient.out_eq ξ).trans h.symm)
    · simp [(QuotientAddGroup.eq_zero_iff l).2 (U.2.2.2 hl)]

omit [T2Space Q] in
theorem overlatticeCosetFunction_apply (U : CompactOpenOverlattice Λ) (ξ : Q ⧸ U.1) (w : W₀) (x : Q) :
    (bx (R := R) U ξ w).1 x = if (x : Q ⧸ U.1) = ξ then w else 0 := by
  show (if (x : Q ⧸ U.1) = ξ then (LinearMap.id : W₀ →ₗ[R] W₀) else 0) w = _
  split <;> rfl

omit [T2Space Q] in
theorem valid {Δ I : Type} [Group Δ] [MulAction Δ I] (free : ∀ (γ : Δ) (i : I), γ • i = i → γ = 1) {τ : Δ → Q}
    (mul : ∀ γ γ' : Δ, τ (γ * γ') = τ γ + τ γ') : (fib R I Λ τ W₀).Valid :=
  have z : τ 1 = 0 := by simpa using mul 1 1
  have sub (γ : Δ) : ∀ φ ∈ fibSub R Λ W₀, (fun x => φ (x - τ γ)) ∈ fibSub R Λ W₀ := fun φ ⟨s, inv⟩ =>
    ⟨⟨s.1.comp_continuous (continuous_sub_right _), s.2.comp_homeomorph (Homeomorph.subRight (τ γ)), Set.subset_univ _⟩,
      fun l hl x => by simp only [add_sub_right_comm]; exact inv l hl _⟩
  ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun a => funext fun x => by simp [fib, z],
    fun γ γ' a => funext fun x => by simp [fib, mul, sub_sub], fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
    fun γ _ => sub γ, fun γ _ a (m : a ∈ (⊥ : Submodule R (Q → W₀))) => by
      obtain rfl := (Submodule.mem_bot R).1 m
      exact (Submodule.mem_bot R).2 rfl⟩

end lattices

end ArtinAllFieldsProofs.StrataBlockAnnihilation.FibreCubesAndLattices
