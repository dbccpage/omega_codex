import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.Ker
set_option linter.unusedSectionVars false
open C.Rec Loc
open Z.K (cob herm Frac gauss push)
variable {p : ℕ} [hp : Fact p.Prime] {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]
  [Nonempty J] {𝔈 : Curve p} {Q : Quad p k 𝔈} {s : Bool} {d d' : ℕ} {𝔠 : Cut p} {Ω : ℂ_[p]} {μ : (k → ℤ) → Pole p Unit → ℂ_[p]}
  {κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]} {Γ : Type} [Group Γ] [MulAction Γ I]

variable (s) in
theorem exists_form {𝒰 : Set (Submodule k (J → k))} {g : ((J → k) → ℤ) → Data p J d d' → ℂ_[p]} (lin : ∀ φ, g φ ∈ fac Q.ι Data.fn)
    (add : ∀ φ ψ, Good 𝔠 𝒰 φ → Good 𝔠 𝒰 ψ → g (φ + ψ) = g φ + g ψ) :
    ∃ L : Frac J →ₛₗ[Q.ι] ℂ_[p], ∀ φ, Good 𝔠 𝒰 φ → ∀ x : Data p J d d', L (x.fr Q s φ) = g φ x := by
  let X := {φ : (J → k) → ℤ // Good 𝔠 𝒰 φ}
  have h := fac_prod (ι := Q.ι) (fun (φ : X) l => (φ.1 l : ℂ)) Data.fn (g ·.1) (fun x => fac_of_rel fun t c e => by
    have E (t : Finset X) : extend 𝔠 𝒰 (g · x) (fun l => Q.ι ((∑ φ ∈ t, c φ • fun l => (φ.1 l : ℂ)) l)) = ∑ φ ∈ t, Q.ι (c φ) * g φ.1 x := by
      rw [← t.sum_coe_sort, ← t.sum_coe_sort]
      simpa [mul_comm] using extend_eq (f := (g · x)) (fun φ ψ a b => congrFun (add φ ψ a b) x) (fun φ : t => φ.1.2) fun φ => Q.ι (c φ)
    rw [← E, e]
    exact E ∅) fun φ => lin _
  refine (fac_of_rel (ι := Q.ι) (f := fun z : X × Data p J d d' => z.2.fr Q s z.1.1) (a := fun z => g z.1.1 z.2) fun t c e => ?_).imp
    fun L h φ a x => h (⟨φ, a⟩, x)
  refine fac_rel h (x := id) ?_
  ext l y u w
  obtain ⟨S, inf, H⟩ := exists_box Q t (fun z => z.1.2.tame) l (t.eventually_all.2 fun z _ => z.2.cc.smooth.eventually_eq y)
  have : ∑ z ∈ t, (c z * z.1.1 l * z.2.Ψ y * z.2.P.eval u) • z.2.R = 0 := by
    refine MvPolynomial.funext_set (fun i => star ∘ Q.emb s '' S i)
      (fun i => (inf i).image (star_injective.comp (Q.emb s).injective).injOn) fun w hw => ?_
    choose x hx eq using fun i => hw i trivial
    obtain rfl : star (Q.emb s ∘ x) = w := funext eq
    rw [map_zero, map_sum]
    refine .trans ?_ (congrFun₂ e (Q.emb s ∘ x) u)
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun z hz => by simp [Data.fr_apply, Data.fn, (H x hx).1 z hz, (H x hx).2 z hz, mul_assoc]
  simpa [Data.fn, mul_assoc] using congrArg (MvPolynomial.eval w) this

theorem exists_choice {ι : ℂ →+* ℂ_[p]} (ρ : Γ →* GL J ℂ) (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1)
    (S : List I → (Frac J →ₛₗ[ι] ℂ_[p]) → Prop) (nil : S [] 0) (ex : ∀ t, ∃ L, S t L)
    (smul : ∀ (γ : Γ) t L, S (t.map (γ • ·)) L → S t (L.comp (push (ρ γ)))) : ∃ β, Z.K.IsCochain ρ β ∧ ∀ t, S t (β t) := by
  obtain ⟨g, hg⟩ := Z.K.exists_frame free
  choose L hL using ex
  have m (a b : GL J ℂ) (α) : push a (push b α) = push (a * b) α := by ext; simp [push, mul_assoc]
  refine ⟨fun | [] => 0 | i :: t => (L ((i :: t).map ((g i)⁻¹ • ·))).comp (push (ρ (g i)⁻¹)), ⟨rfl, ?_⟩, ?_⟩
  · rintro γ (_ | ⟨i, t⟩) α <;> simp [hg, m, Function.comp_def, mul_smul]
  · rintro (_ | ⟨i, t⟩)
    exacts [nil, smul _ _ _ (hL _)]

variable (h : Q.IsKernel 𝔠 μ κ) (hμ : Q.IsEis s Ω μ) (ρ : Γ →* GL J k) (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) {v : I → FramedVertex k J}
  (hv : ∀ γ i, v (γ • i) = ρ γ • v i) {H : I → Matrix J J ℂ} (hH : ∀ i, IsForm (Q.emb s) (v i).U (H i))
  (smul : ∀ γ i z w, herm (H (γ • i)) ((ρ γ).val.map (Q.emb s) *ᵥ z) ((ρ γ).val.map (Q.emb s) *ᵥ w) = herm (H i) z w)

variable (Q s d d' 𝔠 Ω κ v H) in
def Compares : Prop := ∃ β : List I → Frac J →ₛₗ[Q.ι] ℂ_[p], Z.K.IsCochain ((GeneralLinearGroup.map (Q.emb s)).comp ρ) β ∧
  (∀ t, sInf (subs (fun i => (v i).U) t) ≠ ⊥ ∨ t.length + 1 ≠ Fintype.card J → β t = 0) ∧
  ∀ (u : J → I) φ, Good 𝔠 (Set.range fun i => (v (u i)).U) φ → ∀ x : Data p J d d',
    M.pair (κ (tup (v ∘ u)) φ) (x.vec Q s) = Q.per Ω (d + Fintype.card J) d' * (th Q s (H ∘ u) φ x + cob (β · (x.fr Q s φ)) (tup u))

include h hμ free hv hH smul

theorem compares_of_all (X : Set I) (stable : ∀ γ : Γ, ∀ i ∈ X, γ • i ∈ X) (all : ∀ χ, ∃ i ∈ X, (v i).U = kr χ)
    (hX : ∀ i ∈ X, ∃ χ, (v i).U = kr χ ∧ H i = sqf (Q.emb s) χ) : Compares Q s d d' 𝔠 Ω κ ρ v H := by
  letI : DistribMulAction Γ (Data p J d d' → ℂ_[p]) :=
    { smul γ a := a ∘ Data.act Q s (ρ γ)
      one_smul a := funext fun x => congrArg a (by rw [map_one, Data.act_one])
      mul_smul γ δ a := funext fun x => congrArg a (by rw [map_mul, Data.act_mul])
      smul_zero _ := rfl
      smul_add _ _ _ := rfl }
  let U i := (v i).U
  have hU : Moves ρ U := fun γ i => congrArg FramedVertex.U (hv γ i)
  have p0 : Q.per Ω (d + Fintype.card J) d' ≠ 0 :=
    div_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (neg_ne_zero.2 Complex.two_pi_I_ne_zero))) (pow_ne_zero _ hμ.ne)
  have c0 : 𝔠.c ≠ 0 := fun e => 𝔠.coprime ((dvd_zero p).trans (e ▸ 𝔠.dvd))
  have G {t} {φ : (J → k) → ℤ} (a : Good 𝔠 (subs U t) φ) : Good 𝔠 (subs FramedVertex.U (t.map v)) φ := by rwa [subs_map_eq_subs_comp]
  have ap (F : (J → I) → Data p J d d' → ℂ_[p]) (t x) : ofTup F t x = ofTup (F · x) t := by
    obtain l | ⟨u, rfl⟩ := length_ne_card_or_eq_tup J t
    exacts [by simp [ofTup_ne l], by simp]
  have E1 : Eqv 𝔠 ρ U fun t φ (x : Data p J d d') => (Q.per Ω (d + Fintype.card J) d')⁻¹ * Dual.ev (x.vec Q s) (lift h.1 (t.map v) φ) := by
    refine ⟨fun t φ ψ a b => ?_, fun γ t φ a => ?_, fun t φ a b => ?_⟩ <;> ext x
    · rw [(eqv_lift h.1).add _ φ ψ (G a) (G b), map_add, mul_add]; rfl
    · have a := G a
      rw [show (t.map (γ • ·)).map v = (t.map v).map (ρ γ • ·) by simp [hv]] at a ⊢
      rw [(eqv_lift h.1).smul _ _ _ a, Dual.ev_smul, Data.pull_vec]; rfl
    · rw [(eqv_lift h.1).rel _ φ (G a) (by rwa [subs_map_eq_subs_comp]), map_zero, mul_zero]; rfl
  have E2 : Eqv 𝔠 ρ U fun t φ => ofTup (fun u => th (d := d) (d' := d') Q s (H ∘ u) φ) t :=
    .ofTup (fun u φ ψ a b => funext (th_add (fun j => hH (u j)) a b)) (fun γ u φ _ => funext (th_act (ρ γ) fun j => smul γ (u j)))
      fun u φ b => funext (th_rel (fun j => hH (u j)) b)
  obtain ⟨g, hg, lin, e⟩ := (E1.sub E2).exact
    (fun t φ a => funext fun x => by
      simp only [Z.K.cob_apply, Pi.sub_apply, ap]
      rw [Z.K.cob_sub, Z.K.cob_mul, ← Z.K.map_cob, ← Z.K.cob_map v (lift h.1 · φ), lift_closed h (G a), th_cob Q s (fun i _ => hH i) a]
      simp) free hU X stable all
    (fun t φ a b => funext fun x => by
      rw [Pi.sub_apply, lift_eq h hμ (G a) (List.forall_mem_map.2 fun i m => (hX i (b i m)).imp fun _ => And.left),
        sczechCocycle_vec hμ (fun i m => hX i (b i m)) a, ap, inv_mul_cancel_left₀ p0, sub_self]; rfl)
    (fac Q.ι Data.fn).toAddSubgroup (fun γ _ b => Data.fac_act Q s b (ρ γ)) (nsmul_right_injective c0)
    (fun b m => ⟨(𝔠.c : ℂ_[p])⁻¹ • b, (fac Q.ι Data.fn).smul_mem _ m, by
      rw [← Nat.cast_smul_eq_nsmul ℂ_[p], smul_inv_smul₀ (Nat.cast_ne_zero.2 c0)]⟩)
    fun t φ a => (fac Q.ι Data.fn).sub_mem ((fac Q.ι Data.fn).smul_mem _ (Data.fac_vec Q s _)) <| by
      obtain l | ⟨u, rfl⟩ := length_ne_card_or_eq_tup J t
      · simp [ofTup_ne l]
      rw [subs_tup_eq_range] at a
      rw [ofTup_apply_tup]
      exact fac_th (fun j => hH (u j)) a
  obtain ⟨β, hβ, S⟩ := exists_choice (ι := Q.ι) ((GeneralLinearGroup.map (Q.emb s)).comp ρ) free
    (fun t L => (sInf (subs U t) ≠ ⊥ ∨ t.length + 1 ≠ Fintype.card J → L = 0) ∧
      (t.length + 1 = Fintype.card J → ∀ φ, Good 𝔠 (subs U t) φ → ∀ x : Data p J d d', L (x.fr Q s φ) = g t φ x))
    ⟨fun _ => rfl, fun _ φ a => congrFun (hg.rel _ φ a (by simp [subs])).symm⟩
    (fun t => by
      by_cases b : sInf (subs U t) ≠ ⊥ ∨ t.length + 1 ≠ Fintype.card J
      · exact ⟨0, fun _ => rfl, fun l φ a => congrFun (hg.rel _ φ a (b.neg_resolve_right l)).symm⟩
      · exact (exists_form s (lin t) (hg.add t)).imp fun L e => ⟨b.elim, fun _ => e⟩)
    fun γ t L S => by
      simp only [ne_eq, hU.bot, List.length_map] at S
      refine ⟨fun b => by rw [S.1 b]; rfl, fun l φ a x => ?_⟩
      have a' := hU.good (γ := γ⁻¹) (t := t.map (γ • ·)) (𝔠 := 𝔠) (φ := φ) (by simpa [Function.comp_def])
      have : _ = g t _ (Data.act Q s (ρ γ) _) := (S.2 l _ a' (x.act Q s (ρ γ)⁻¹)).trans (congrFun (hg.smul γ t _ a') _)
      rwa [← Data.push_fr Q s _ (ρ γ), ← Data.act_mul, inv_mul_cancel, Data.act_one,
        show (φ ∘ (ρ γ⁻¹).val.mulVec) ∘ (ρ γ).val.mulVec = φ by ext; simp] at this
  refine ⟨β, hβ, fun t => (S t).1, fun u φ a x => ?_⟩
  replace a : Good 𝔠 (subs U (tup u)) φ := by rwa [subs_tup_eq_range]
  rw [Z.K.cob_congr fun t m l => (S t).2 (l.trans (length_tup_eq_card u)) φ (face a m) x, ← Z.K.cob_apply (g · φ), ← (e _ φ a).1, Pi.sub_apply, ofTup_apply_tup,
    add_sub_cancel, mul_inv_cancel_left₀ p0, map_tup_eq_tup_comp]
  rfl

variable (d d') in
theorem compares : Compares Q s d d' 𝔠 Ω κ ρ v H := by
  let χ (x : Σ _ : J → k, Γ) := x.1 ᵥ* (ρ x.2)⁻¹.val
  have e (γ : Γ) (x) : χ (γ • x) ᵥ* (ρ γ).val = χ x := by cases x; simp [χ, Matrix.mul_inv_rev]
  obtain ⟨β, hβ, z, C⟩ := compares_of_all (d := d) (d' := d') h hμ ρ (v := Sum.elim v fun x => ⟨ρ x.2, kr (χ x)⟩)
    (H := Sum.elim H fun x => sqf (Q.emb s) (χ x))
    (fun γ => Sum.rec (fun i e => free γ i (Sum.inl_injective e)) fun x e => mul_eq_right.1 (congrArg Sigma.snd (Sum.inr_injective e)))
    (fun γ => Sum.rec (hv γ) fun x => FramedVertex.ext (ρ.map_mul _ _) (map_eq_iff.2 ((comap_ker_dotProduct _ _).trans (congrArg kr (e γ x))).symm).symm)
    (Sum.rec hH fun x => isForm_squareForm _ _) (fun γ => Sum.rec (smul γ) fun x z w => (herm_vecMul _ (χ (γ • x)) _ z w).trans (by rw [e]; rfl))
    (Set.range .inr) (fun γ => Set.forall_mem_range.2 fun x => ⟨γ • x, rfl⟩) (fun c => ⟨_, ⟨⟨c, 1⟩, rfl⟩, by simp [χ]⟩)
    (Set.forall_mem_range.2 fun x => ⟨_, rfl, rfl⟩)
  refine ⟨fun t => β (t.map .inl), ⟨hβ.nil, fun γ t α => ?_⟩, fun t b => z _ (by rwa [subs_map_eq_subs_comp, List.length_map]), fun u φ a x => ?_⟩
  · simpa [Function.comp_def] using hβ.smul γ (t.map .inl) α
  · have := C (.inl ∘ u) φ a x
    rwa [← map_tup_eq_tup_comp Sum.inl, Z.K.cob_map] at this

end ArtinSoluble.L.Op.Ker
