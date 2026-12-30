import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.DiagonalVertices
noncomputable section
open scoped Classical
open Function Matrix
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron
open ArtinSoluble.Z.K (Af Pl idem cob prism)
variable {p : ℕ} [Fact p.Prime] {E J J₀ R : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₀] [DecidableEq J₀] [CommRing R]
  {P : Set (Pl E)} {χ : Eˣ →* R} (e : J₀ × ZMod p ≃ J) {b c : List (LVx E J) → Set (J → Af E) → R} {n : ℕ} {τ : GL J E}

def cj (τ : GL J E) (v : LVx E J) : LVx E J := (τ * v.1 * τ⁻¹, v.2.map τ.val.mulVecLin)

theorem cj_iterate_eq_cj_pow (j : ℕ) : (cj τ)^[j] = cj (τ ^ j) := by
  induction j with
  | zero => funext; simp [cj]
  | succ j ih => funext; simp [ih, cj, pow_succ, mul_assoc, Submodule.map_comp]

variable (P) in
def nm (c : List (LVx E J) → Set (J → Af E) → R) (s : List (LVx E J)) (U : Set (J → Af E)) : R := if IsTest (punct P) U then c s U else 0

theorem norm_mem_cochains (h : (lin J P χ).IsCochain c) : nm P c ∈ cochains P χ actVx id Prod.snd := by
  refine ⟨by ext; simp [nm, h.nil], fun s => ite_mem_supportedDistributions (h.dist s trivial) (h.supp s · trivial), fun γ s U => ?_⟩
  by_cases t : IsTest (punct P) U <;> simp only [nm, test_mv, t, if_true, if_false, mul_zero]
  exact h.sym _ ⟨γ, rfl⟩ s _ trivial t

variable (P χ n τ c b) in
structure IsUniv : Prop where
  mem : b ∈ cochains P χ actVx id Prod.snd
  cl : tot p (cj τ) (mv P τ) n 1 b = 0
  htpy : ∃ h ∈ cochains P χ (fun γ => Prod.map (actVx γ) (@id (GL J E))) id (·.1.2), (∀ s, Fintype.card J + 1 ≤ s.length → h s = 0) ∧
    ∀ s, b (s.map Prod.fst) = nm P c (s.map fun v => (v.1.1 * v.2, v.1.2)) + tot p (Prod.map (cj τ) (τ * ·)) (mv P τ) (n + 1) (-1) h s

variable (n) in
theorem exists_univ (ch : (p : R) = 0) (hc : (lin J P χ).IsCocycle (Fintype.card J) c) (o : τ ^ p = 1) (dt : τ.det = 1) : ∃ b, IsUniv (p := p) P χ b c n τ := by
  have C := isClass (p := p) P χ (fun γ => Prod.map (actVx γ) (@id (GL J E))) id (·.1.2) (f := Prod.map (cj τ) (τ * ·))
    (by funext; simp [cj_iterate_eq_cj_pow, o, cj, Prod.map]) o (τ * · * τ⁻¹) (fun _ => rfl)
    (fun γ v => by simp only [Prod.map, cj, actVx, ← Submodule.map_comp, ← mulVecLin_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, id])
    fun _ => rfl
  have m := norm_mem_cochains hc.toIsCochain
  let u (v : LVx E J × GL J E) : LVx E J := (v.1.1 * v.2, v.1.2)
  have xm := comap_mem (a' := fun γ => Prod.map (actVx γ) id) (ρ' := id) (F' := (·.1.2)) m u id (fun _ => rfl) (by simp [u, actVx, mul_assoc]) fun _ => rfl
  have cl : tot p (Prod.map (cj τ) (τ * ·)) (mv P τ) n 1 (fun s => nm P c (s.map u)) = 0 := by
    ext s U
    rw [tot_map (f := actVx τ) fun v => by simp [u, cj, actVx, mul_assoc]]
    have this (j s) : nm P c (List.map (actVx τ)^[j] s) ((mv P τ)^[j] U) = nm P c s U := by
      induction j with
      | zero => simp
      | succ j ih => rw [← ih, iterate_succ', iterate_succ']; refine .trans ?_ (m.2.2 τ _ _); simp [dt]
    simp only [tot_apply, this]
    by_cases t : IsTest (punct P) U
    · simp [nm, t, alt_const, ch, hc.closed _ U trivial t]
    · simp [nm, t]
  obtain ⟨h, hm, hl, he⟩ := C.strict (ℓ := Fintype.card J + 1) (r := (·.1, 1)) xm rfl (fun j => by rw [Prod.map_iterate]; rfl)
    (fun x => prism_mem (fun _ => rfl) fun _ _ => rfl) cl fun s l => by
      ext U; rw [nm, nm, hc.deg _ (by simpa using l.ne'), hc.deg _ (by simpa using l.ne')]
  generalize hy : (fun s => nm P c (List.map u s)) + _ = y at he
  have ye (s) : y ((List.map Prod.fst s).map (·, 1)) = y s := by rw [List.map_map]; exact he s
  refine ⟨fun s => y (s.map (·, 1)), comap_mem (hy ▸ add_mem xm (C.tot_mem hm)) _ id (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl, funext fun s => ?_,
    h, hm, hl, fun s => (ye s).trans (hy ▸ rfl)⟩
  obtain ⟨s, rfl⟩ := (Prod.fst_surjective (β := GL J E)).list_map s
  rw [← tot_map (f' := Prod.map (cj τ) (τ * ·)) (u := Prod.fst) fun _ => rfl]
  simp only [ye]
  rw [show (fun s => y s) = _ from hy.symm, map_add, cl, tot_tot C.hf C.hg]; simp

theorem face_zero {Γ V : Type} {a : Γ → V → V} {ρ F x} (m : x ∈ cochains P χ a ρ F) (o : Fin n ≃ J) {v : Finset (Fin n) → V} (hv : F ∘ v = coord E o)
    {U : J → Set (Af E)} (t : ∀ i, IsTest (punct P) (U i)) (s) (f : Face s) : x (s.map v) (Set.univ.pi U) = 0 := by
  by_cases ne : s = []; simp [ne, m.1]
  exact (m.2.1 _).2 _ fun _ => Set.disjoint_left.2 fun y a => by rw [List.map_map, hv]; exact face_disjoint o f ne fun j => (t j).sub (a j trivial)

theorem test_pi [Nonempty J] {U : J → Set (Af E)} (t : ∀ i, IsTest (punct P) (U i)) : IsTest (punct P) (Set.univ.pi U) :=
  have j := Classical.arbitrary J
  (IsTest.pi t).of_sub fun _ m => ((t j).sub (m j trivial)).imp (mt (congrFun · j)) (mt (congrFun · j))

theorem pw_univ_pi_eq_univ_pi_dl (U : J₀ → Set (Af E)) : pw e (Set.univ.pi U) = Set.univ.pi (dl e U) := by
  ext y; simp only [pw, Set.mem_setOf, Set.mem_univ_pi, e.surjective.forall]; rw [forall_comm]; simp [sl, dl]

theorem IsUniv.cube [Nonempty J] (h : IsUniv (p := p) P χ b c n τ) {U : J → Set (Af E)} (t : ∀ i, IsTest (punct P) (U i)) :
    kuhn (b · (Set.univ.pi U)) (fun T => (1, coord E (Fintype.equivFin J).symm T)) = cube (Fintype.equivFin J).symm c (Set.univ.pi U) := by
  obtain ⟨k, m, l, eq⟩ := h.htpy
  let v (T) : LVx E J × GL J E := ((1, coord E (Fintype.equivFin J).symm T), 1)
  have := kuhn_cob_rel (face_zero (v := v) m _ rfl t)
  refine (kuhn_id _ _).trans (.trans ?_ (kuhn_id _ _).symm)
  rw [← sub_eq_zero, ← kuhn_sub, ← this]
  refine kuhn_congr fun s n _ => sub_eq_of_eq_add' ?_
  have := congrFun (eq (s.map v)) (Set.univ.pi U)
  simp only [Pi.add_apply, tot_apply, fun f => l ((s.map v).map f) (by simp [n])] at this
  simpa [nm, test_pi t, comp_def, v, ArtinSoluble.Z.K.cob_map, coord] using this

def dv (v : LVx E J₀) : LVx E J := (dg e v.1, dgF e v.2)

theorem IsUniv.lead [Nonempty J₀] (h : IsUniv (p := p) P χ b c n (tau E e)) (ch : (p : R) = 0) (odd : Odd p) {μ c₀} (sy : HasSymbol P μ c)
    (h₀ : (lin J₀ P (χ ^ p)).IsCocycle (Fintype.card J₀) c₀) (sy₀ : HasSymbol P (μ ^ p) c₀) (un : ∃ U, IsTest (punct P) U ∧ IsUnit (μ U)) :
    ∃ κ : ℤ, IsUnit (κ : R) ∧ ∃ k ∈ diagCo P χ e, ∀ s, s.length ≤ Fintype.card J₀ + 1 →
      tot p id (mv P (tau E e)) (n + 1) (-1) k s = b (s.map (dv e)) - κ • up P e c₀ s := by
  have := e.symm.nonempty
  obtain ⟨u, -, su⟩ := sy
  obtain ⟨u₀, -, su₀⟩ := sy₀
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, ∀ U : J₀ → Set (Af E), (∀ i, IsTest (punct P) (U i)) →
      κ * kuhn (b · (pw e (Set.univ.pi U))) (fun T => dv e (1, coord E (Fintype.equivFin J₀).symm T)) = ∏ i, μ (U i) ^ p := by
    let e' := e.trans (Fintype.equivFin J)
    have o : IsOrbits p (rot e') fun a => Fintype.equivFin J₀ (e'.symm a).1 :=
      ⟨odd, rot_order e', (Fintype.equivFin J₀).surjective.comp (Prod.fst_surjective.comp e'.symm.surjective), fun a b => by
        obtain ⟨⟨i, k⟩, rfl⟩ := e'.surjective a; obtain ⟨⟨j, l⟩, rfl⟩ := e'.surjective b
        simp [rot_pow, show ∃ j : ℕ, k + j = l from ⟨(l - k).val, by simp⟩]⟩
    obtain ⟨κ, hκ⟩ := o.cube (by simp [ch]) h.cl (v := fun T => (1, coord E (Fintype.equivFin J).symm T))
      (fun T => Prod.ext (by simp [cj]) (Submodule.ext fun v => by
        have this (j) : Fintype.equivFin J (rot e j) = rot e' (Fintype.equivFin J j) := by simp [rot, e']
        simp only [cj, mem_map_gl, mem_coord, tau_inv_val, permMatrix_mulVec]
        rw [(rot e).surjective.forall]; simp [this]))
      (fun U : {U : J₀ → Set (Af E) // ∀ i, IsTest (punct P) (U i)} => pw e (Set.univ.pi U.1)) (fun _ => rotation_power_eq ..)
      fun s U => by rw [pw_univ_pi_eq_univ_pi_dl]; exact face_zero h.mem _ rfl (fun _ => U.2 _) s
    refine ⟨u * κ, fun U t => ?_⟩
    have a := hκ ⟨U, t⟩
    nth_rw 2 [pw_univ_pi_eq_univ_pi_dl] at a
    rw [h.cube (U := dl e U) fun _ => t _] at a
    have k := su (dl e U) fun _ => t _
    simp only [← a, ← e.prod_comp, Fintype.prod_prod_type] at k
    simp only [dl, e.symm_apply_apply, Finset.prod_const, Finset.card_univ, ZMod.card] at k
    rw [← k, Int.cast_mul, zsmul_eq_mul, mul_assoc]; congr 3
    refine funext fun T => Prod.ext (map_one _) (Submodule.ext fun v => ?_)
    simp only [dv, mem_diagonalSubmodule, mem_coord, Finset.mem_filter_univ, e.surjective.forall]
    rw [forall_comm]; simp [e', sl]
  have uκ : IsUnit (κ : R) := by
    obtain ⟨U, t, un⟩ := un
    exact isUnit_of_mul_isUnit_left ((hκ _ fun _ => t).symm ▸ IsUnit.prod_univ_iff.2 fun _ => un.pow p)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℤ, (κ' * κ : R) = 1 := by
    rcases (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).irreducible.isCoprime_or_dvd κ with ⟨a, b, k⟩ | ⟨a, rfl⟩
    · exact ⟨b, by simpa [ch] using congrArg (Int.cast : ℤ → R) k⟩
    · exact ⟨0, by simpa [ch] using uκ⟩
  refine ⟨κ' * u₀, by rw [Int.cast_mul]; exact (IsUnit.of_mul_eq_one _ hκ').mul (u₀.isUnit.map (Int.castRingHom R)),
    IsFlat.trivial (x := (fun s => b (s.map (dv e))) - (κ' * u₀) • up P e c₀) ch ⟨sub_mem ?_ (zsmul_mem (up_mem e h₀.toIsCochain) _), ?_, fun U t => ?_⟩ le_rfl⟩
  · exact comap_mem h.mem _ (dg e) (fun _ => rfl) (fun γ v => Prod.ext (map_mul ..) (diagonalSubmodule_map ..)) fun _ => rfl
  · rw [map_sub, map_zsmul, tot_up e ch, show up P e (fun s U => cob (c₀ · U) s) = 0 from
      funext₂ fun s U => ite_eq_right_iff.2 fun t => h₀.closed s _ trivial (isTest_diagonal_preimage e t), smul_zero, sub_zero]
    exact funext fun s => (tot_map (fun v => (Prod.ext (tau_comm e _).mul_inv_cancel (diagonalSubmodule_map_rotation e _)).symm) b s).trans (congrFun h.cl _)
  · have a : (u₀ : ℤ) * kuhn (c₀ · (Set.univ.pi U)) (fun T => (1, coord E (Fintype.equivFin J₀).symm T)) = _ := (su₀ U t).trans (hκ U t).symm
    simp only [Pi.sub_apply, Pi.smul_apply, up, if_pos (isTest_power e (test_pi t)), diagonal_preimage_power]
    simp only [kuhn_sub, zsmul_eq_mul, kuhn_const_mul]
    rw [Int.cast_mul, mul_assoc, a, ← mul_assoc, hκ', one_mul, sub_eq_zero]; exact kuhn_map _ _ (b · _)

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
