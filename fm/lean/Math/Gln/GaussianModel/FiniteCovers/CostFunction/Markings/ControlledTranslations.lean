import Gln.GaussianModel.FiniteCovers.CostFunction.Forcing
import Gln.GaussianModel.FiniteCovers.CostFunction.FourthMoments
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Equiv

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω Ω' A S I I' H H' κ : Type}

theorem lens_ext {l m : Lens Ω A} (g : ∀ x, l.get x = m.get x) (s : ∀ a x, l.set a x = m.set a x) : l = m := by
  cases l; cases m; congr; exacts [funext g, funext₂ s]

theorem restrict_restrict (M : Model G Ω') (l : Lens Ω' Ω) (m : Lens Ω A) : (M.restrict l).restrict m = M.restrict (l.trans m) := rfl

theorem restrict_prod (M : Model G (Ω' × S)) (l : Lens Ω' Ω) (m : Lens S A) : (M.restrict (l.prod m)).restrict .fst = (M.restrict .fst).restrict l := by
  rw [restrict_restrict, restrict_restrict]; congr 1; apply lens_ext <;> simp

theorem restrict_prod' (M : Model G (Ω' × S)) (l : Lens Ω' Ω) : (M.restrict (l.prod .id)).restrict .snd = M.restrict .snd := by
  rw [restrict_restrict]; congr 1; apply lens_ext <;> simp

theorem gate_ext {g h : P.Gates} (e : ∀ z, g.1 z = h.1 z) : g = h := Subtype.ext (funext e)

def controlledGate : (S → Perm Ω) →* Perm (Ω × S) := .mk' prodCongrLeft fun _ _ => rfl

@[simp] theorem controlled_perm_apply (f : S → Perm Ω) (x) : controlledGate f x = (f x.2 x.1, x.2) := rfl

variable [Fact (G.sites ⊆ P.sitesᶜ)] {α β : (I → H) → Perm Ω} {q : Z → S → I → H} {M : Model G Ω} {B : P.Band}

def shift (N : Model G (Ω × S)) (α : (I → H) → Perm Ω) (h : Stepwise q) : P.Gates :=
  N.gates ⟨fun z => controlledGate fun s => α (q z s), h.comp fun q => controlledGate fun s => α (q s)⟩

theorem shift_apply (N : Model G (Ω × S)) (h : Stepwise q) (z) : (shift N α h).1 z = N.gate (controlledGate fun s => α (q z s)) := rfl

theorem shift_mul (N : Model G (Ω × S)) {γ : (I → H) → Perm Ω} {q₁ q₂ : Z → S → I → H} (h : Stepwise q) (h₁ : Stepwise q₁) (h₂ : Stepwise q₂)
    (e : ∀ z s, γ (q z s) = α (q₁ z s) * β (q₂ z s)) : shift N γ h = shift N α h₁ * shift N β h₂ := gate_ext fun z => by
  simp only [Subgroup.coe_mul, Pi.mul_apply, shift_apply, e, ← map_mul]; rfl

theorem shift_lens (N : Model G (Ω' × S)) (l : Lens Ω' Ω) (h : Stepwise q) :
    shift N (fun h => l.perm (α h)) h = shift (N.restrict (l.prod .id)) α h := gate_ext fun z => by
  rw [shift_apply, shift_apply, Model.gate_restrict_eq_gate_perm]; rfl

theorem commute_shift (N : Model G (Ω × S)) (h : Stepwise q) {g : Perms Z Ω} (c : ∀ z h, Commute (α h) (g.1 z)) :
    Commute (shift N α h) ((N.restrict .fst).gates g) := by
  rw [Model.gates_restrict]
  refine Commute.map ?_ N.gates
  exact Subtype.ext (funext fun z => Equiv.ext fun x => Prod.ext (DFunLike.congr_fun (c z _) x.1) rfl)

def Avoids (l : Lens Ω A) (γ : Perm Ω) : Prop := ∀ a x, γ (l.set a x) = l.set a (γ x)

theorem Avoids.get {l : Lens Ω A} {γ} (h : Avoids l γ) (x) : l.get (γ x) = l.get x := by simpa using congrArg l.get (h (l.get x) x)

theorem Avoids.commute {l : Lens Ω A} {γ} (h : Avoids l γ) (δ) : Commute γ (l.perm δ) := Equiv.ext fun x => by simp [h.get, h _ _]

def Steady (M : Model G Ω) (α : (I → H) → Perm Ω) (V : Z → Set H) (ρ η : ℝ) (Y : B.BandFlag) : Prop :=
  ∀ ⦃S : Type⦄ [Fintype S] [Nonempty S] ⦃N : Model G (Ω × S)⦄, N.restrict .fst = M → ∀ ⦃q : Z → S → I → H⦄ (h : Stepwise q),
    (∀ z, B.ψ z ≠ 0 → ∀ i, pr (q z · i ∉ V z) ≤ ρ) → moves (shift N α h) Y ≤ η

theorem prob_not_le_of_forall [Fintype S] {E : S → Prop} {ρ : ℝ} (p : 0 ≤ ρ) (h : ∀ s, E s) : pr (¬E ·) ≤ ρ := by simpa [h]

namespace Steady
variable {V V' : Z → Set H} {ρ ρ' η η' t : ℝ} {Y Y' : B.BandFlag}

theorem comap (s : Steady M α V ρ η Y) {β : (I' → H') → Perm Ω} {V' : Z → Set H'} (π : I → I') (f : I → H' → H)
    (e : ∀ h, β h = α fun i => f i (h (π i))) (m : ∀ z, B.ψ z ≠ 0 → ∀ i, ∀ h ∈ V' z, f i h ∈ V z) : Steady M β V' ρ η Y := fun S _ _ N n q h r => by
  obtain rfl := funext e
  exact s n (h.comp fun q s i => f i (q s (π i))) fun z p i => (prob_mono₇ fun _ => mt (m z p i _)).trans (r z p _)

theorem mono (s : Steady M α V ρ η Y) (r : ρ' ≤ ρ) (e : η ≤ η') : Steady M α V ρ' η' Y :=
  fun _ _ _ _ n _ h k => (s n h fun z p i => (k z p i).trans r).trans e

theorem subset (s : Steady M α V ρ η Y) (v : ∀ z, B.ψ z ≠ 0 → V' z ⊆ V z) : Steady M α V' ρ η Y :=
  s.comap id (fun _ => id) (fun _ => rfl) fun z p _ => v z p

theorem mul (s : Steady M α V ρ η Y) (s' : Steady M β V ρ η' Y) : Steady M (fun h => α h * β h) V ρ (η + η') Y := fun S _ _ N n q h r => by
  rw [shift_mul (α := α) (β := β) N h h h fun _ _ => rfl]; exact (moves_mul ..).trans (add_le_add (s n h r) (s' n h r))

theorem inv (s : Steady M α V ρ η Y) : Steady M (fun h => (α h)⁻¹) V ρ η Y := fun S _ _ N n q h r => by
  rw [show shift N (fun h => (α h)⁻¹) h = (shift N α h)⁻¹ from (map_inv N.gates _).symm ▸ rfl, moves_inv]; exact s n h r

theorem lens {M : Model G Ω'} {l : Lens Ω' Ω} (s : Steady (M.restrict l) α V ρ η Y) : Steady M (fun h => l.perm (α h)) V ρ η Y :=
  fun S _ _ N n q h r => by rw [shift_lens]; exact s (by rw [restrict_prod, n]) h r

theorem add (s : Steady M α V ρ η Y) (s' : Steady M α V ρ η' Y') : Steady M α V ρ (η + η') (Y + Y') :=
  fun _ _ _ _ n _ h r => (moves_add ..).trans (add_le_add (s n h r) (s' n h r))

theorem smul (s : Steady M α V ρ η Y) (p : 0 ≤ t) : Steady M α V ρ (t * η) (t • Y) :=
  fun _ _ _ _ n _ h r => (moves_smul _ _ p).trans_le (mul_le_mul_of_nonneg_left (s n h r) p)

theorem gate (s : Steady M α V ρ η Y) {g : Perms Z Ω} (c : ∀ z h, Commute (α h) (g.1 z)) : Steady M α V ρ η (M.gates g • Y) :=
  fun S _ _ N n q h r => by rw [moves_gate_smul_eq_conj, ← n, (commute_shift N h c).symm.inv_mul_cancel]; exact s n h r

theorem force (s : Steady M α V ρ η Y) {gs : List (Perms Z Ω)} (c : ∀ g ∈ gs, ∀ z h, Commute (α h) (g.1 z)) :
    Steady M α V ρ η (force (gs.map M.gates) Y) := fun S _ _ N n q h r =>
  (moves_force_le (List.forall_mem_map.2 fun g m => n ▸ commute_shift N h (c g m)) Y).trans (s n h r)

theorem of_uses {l : Lens Ω A} (u : (M.restrict l).Uses Y) (e : ∀ h, Avoids l (α h)) (p : 0 ≤ η) : Steady M α V ρ η Y := by
  rintro S _ _ N rfl q h -
  rw [restrict_restrict] at u
  rwa [moves, shift, u.fixed fun z a x => by simp [e _ _ _], dist_self]

theorem const (k : Ω → κ) (c : ℝ) {y : L.SubspaceFlag} (p : 0 ≤ η)
    (e : y = M.flag k ∧ (∀ h x, k (α h x) = k x) ∨ y = M.neg k ∧ ∀ h x x', k (α h x) = k (α h x') ↔ k x = k x') :
    Steady M α V ρ η (B.cells fun _ => c • y) := by
  rintro S _ _ N rfl q h -
  have w : (c • y).In P.ConstW := by rcases e with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [(N.restrict _).constW_flag k c, (N.restrict _).constW_neg k c]
  suffices ∀ z, (shift N α h).1 z • y = y by
    rw [moves, gate_smul_cells _ (.const fun t => (w t).2)]; simpa only [aut_smul, this, dist_self]
  intro z
  rw [shift_apply, smul_eq_iff_eq_inv_smul, ← map_inv]
  rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · rw [Model.flag_restrict, Model.gate_smul_flag_eq_flag_comp_symm]; exact N.flag_congr (by simp [Perm.inv_def, e])
  · rw [Model.neg_restrict, Model.gate_smul_neg]; exact N.neg_congr (by simp [Perm.inv_def, e])

end Steady

variable [Linear Z] (T : Target P)

def Tight (M : Model G Ω) (α : (I → H) → Perm Ω) (x : ℝ) (W : Nat.Primes → Z → Set H) (η : ℝ) (Y : T.B.BandFlag) : Prop :=
  ∀ ⦃S : Type⦄ [Fintype S] [Nonempty S] ⦃N : Model G (Ω × S)⦄, N.restrict .fst = M → ∀ ⦃q : Nat.Primes → Z → S → I → H⦄ (h : ∀ p, Fine 2 x (q p)),
    (∀ p ∈ T.primes x, ∀ z, T.B.ψ z ≠ 0 → ∀ s i, q p z s i ∈ W p z) → T.flagDefectAtScaleLeak x (fun p => shift N α (h p).1) Y ≤ η

namespace Tight
variable {T} {W : Nat.Primes → Z → Set H} {x η η' t : ℝ} {Y Y' : T.B.BandFlag}

theorem mono (s : Tight T M α x W η Y) (e : η ≤ η') : Tight T M α x W η' Y := fun _ _ _ _ n _ h k => (s n h k).trans e

theorem lens {M : Model G Ω'} {l : Lens Ω' Ω} (s : Tight T (M.restrict l) α x W η Y) : Tight T M (fun h => l.perm (α h)) x W η Y :=
  fun S _ _ N n q h r => by simp only [shift_lens]; exact s (by rw [restrict_prod, n]) h r

theorem smul (s : Tight T M α x W η Y) (p : 0 ≤ t) : Tight T M α x W (t * η) (t • Y) :=
  fun _ _ _ _ n _ h r => (Target.flagDefectAtScaleLeak_const_smul p).trans_le (mul_le_mul_of_nonneg_left (s n h r) p)

theorem gate (s : Tight T M α x W η Y) {g : Perms Z Ω} (c : ∀ z h, Commute (α h) (g.1 z)) : Tight T M α x W η (M.gates g • Y) :=
  fun S _ _ N n q h r => by simpa only [Target.flagDefectAtScaleLeak_gate_eq_conj, ← n, fun p => (commute_shift N (h p).1 c).symm.inv_mul_cancel] using s n h r

variable (sc : T.Scale x) (c : T.FunctionalBoundedBy x Y) (b : Size x Y)
include sc c b

theorem of_steady (s : Steady M α (fun _ => univ) 0 0 Y) : Tight T M α x W x⁻¹ Y := fun S _ _ N n q h _ => by
  have := sc.two_le
  grw [sc.defect_le_of_displacement_leak le_rfl fun p _ => s n (h p).1 (by simp), mul_zero, add_zero, (sc.defect_leak_one_mem_Icc c (by first | exact b | exact b.norm_le)).2]
  exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by simp)

theorem add (c' : T.FunctionalBoundedBy x Y') (b' : Size x Y') (s : Tight T M α x W η Y) (s' : Tight T M α x W η' Y') :
    Tight T M α x W (η + η' + x⁻¹) (Y + Y') := fun S _ _ N n q h r => by
  have := sc.two_le
  grw [sc.flagDefectLeakAddLe c c' b.norm_le b'.norm_le, s n h r, s' n h r, add_le_add_iff_left]
  exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by simp)

theorem force (s : Tight T M α x W η Y) {gs : List (Perms Z Ω)} (e : ∀ g ∈ gs, ∀ y z, g.1 y = g.1 z) (m : ∀ g ∈ gs, ∀ z h, Commute (α h) (g.1 z)) :
    Tight T M α x W (η + gs.length * x⁻¹ ^ 300) (force (gs.map M.gates) Y) := fun S _ _ N n q h r => by
  grw [sc.leak_defect_force_le c b.norm_le (List.forall_mem_map.2 fun g i y z => congrArg M.gate (e g i y z))
    (List.forall_mem_map.2 fun g i p => n ▸ commute_shift N (h p).1 (m g i)), s n h r, List.length_map]

theorem moves_le [AddCommGroup H] [Nonempty H'] {α : AddChar (I → H) (Perm Ω)} {f : H' → H} {V : Z → Set H'} (s : Tight T M α x W η Y)
    (s' : Steady M (fun h : I → H' => α (f ∘ h)) V 0 η' Y) (p : 0 ≤ η') [Fintype S] [Nonempty S] {N : Model G (Ω × S)} (n : N.restrict .fst = M)
    {ζ : Z → κ} (fine : Fine 2 x ζ) (q : κ → S → I → H) (c' : T.FunctionalBoundedBy (x ^ 3) (shift N α (fine.1.comp q) • Y))
    (split : ∀ p ∈ T.primes x, ∀ k s i, ∃ h, ∀ z, T.B.ψ z ≠ 0 → ζ z = k → h ∈ V z ∧ q k s i - f h ∈ W p z) :
    moves (shift N α (fine.1.comp q)) Y ≤ 2 * (η + x ^ 110 * η') + x⁻¹ := by
  choose! d e using split
  have u := s n (fun p => fine.comp fun k s i => q k s i - f (d p k s i)) fun p m z o s i => (e p m _ s i z o rfl).2
  have v := sc.defect_le_of_displacement_leak (g := fun p => shift N α (fine.1.comp fun k s => f ∘ d p k s)) (Y := Y) p fun p m =>
    s' n (fine.1.comp (d p)) fun z o i => prob_not_le_of_forall le_rfl fun s => (e p m _ s i z o rfl).1
  have w := Target.flagDefectAtScaleLeak_mul_add_one_le.trans (add_le_add u v)
  rw [show (_ * _ : Nat.Primes → P.Gates) = fun _ => shift N α (fine.1.comp q) from funext fun p =>
    (shift_mul N _ _ _ fun z s => by rw [← α.map_add_eq_mul]; congr 1; ext; simp).symm] at w
  have := sc.moves_le (c.mono (le_self_pow₀ (by linarith [sc.two_le]) (by simp))) c' (by first | exact b | exact b.norm_le)
  linarith

end Tight
end FiniteCoverTheory.Cost.Marks
