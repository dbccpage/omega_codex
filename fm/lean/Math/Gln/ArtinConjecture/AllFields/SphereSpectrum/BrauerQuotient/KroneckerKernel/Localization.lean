import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.LinearCochains
noncomputable section
open scoped Classical
open Function Matrix
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron
open ArtinSoluble.Z.K (Af Pl idem cob prism)
variable {p : ℕ} [Fact p.Prime] {E J J₀ R : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₀] [DecidableEq J₀] [CommRing R]
  {Γ Γ₀ V V' : Type} {P : Set (Pl E)} {χ : Eˣ →* R} {τ : GL J E} {n ℓ : ℕ} {ε : ℤˣ}

variable (E J) in
def ends (b : Bool) : Submodule E (J → E) := cond b ⊤ ⊥

theorem ends_map (γ : GL J E) (b) : ends E J b = (ends E J b).map γ.val.mulVecLin := by
  cases b; simp [ends]; ext; rw [mem_map_gl]; rfl

variable (P χ) in
abbrev endCo (a : Γ → V → V) (ρ : Γ → GL J E) : AddSubgroup (List (V × Bool) → Set (J → Af E) → R) :=
  cochains P χ (fun γ => Prod.map (a γ) id) ρ (ends E J ·.2)

section
variable {a : Γ → V → V} {ρ : Γ → GL J E} {x : List (V × Bool) → Set (J → Af E) → R}

variable (P χ a ρ) in
theorem isClass_end {f : V → V} (hf : f^[p] = id) (hτ : τ ^ p = 1) (φ : Γ → Γ) (ha : ∀ γ v, f (a γ v) = a (φ γ) (f v))
    (hρ : ∀ γ, ρ (φ γ) = τ * ρ γ * τ⁻¹) : IsClass (p := p) (Prod.map f id) (mv P τ) (endCo P χ a ρ) :=
  isClass _ _ _ _ _ (by simp [hf]) hτ φ (fun _ => ends_map ..) (fun _ _ => Prod.ext (ha ..) rfl) hρ

def ab (x : List (V × Bool) → Set (J → Af E) → R) (s : List V) (U : Set (J → Af E)) : R := prism (·, false) (·, true) (x · U) s

theorem ab_map (u : V' → V) (s U) : ab x (List.map u s) U = ab (fun s => x (s.map (Prod.map u id))) s U :=
  (prism_pre ..).trans (prism_post (·, false) (·, true) (Prod.map u id) (x · U) s).symm

theorem ab_dist (h : x ∈ endCo P χ a ρ) (s) : IsDist (punct P) (ab x s) := by
  unfold ab; rw [prism_ev]; exact ArtinSoluble.Z.K.prism_mem (S := dists R (punct P)) fun t _ _ => (h.2.1 t).1

theorem ab_eqv (h : x ∈ endCo P χ a ρ) (γ s U) : χ (ρ γ).det * ab x (List.map (a γ) s) (mv P (ρ γ) U) = ab x s U := by
  rw [ab_map]; simp only [ab, prism_mul, h.2.2]

theorem ab_zero {s : List V} (h : ∀ t, t.length = s.length + 1 → x t = 0) : ab x s = 0 := funext fun U => prism_null fun t _ l => congrFun (h t l) U

theorem ab_tot (h : x ∈ endCo P χ a ρ) (f : V → V) (g s U) : tot p f g n (-ε) (ab x) s U = -ab (tot p (Prod.map f id) g (n + 1) ε x) s U := by
  have z (b : Bool) : x (s.map (·, b)) U = 0 := (h.2.1 _).2 U fun t => Set.disjoint_left.2 fun y m k => by
    simp only [stable, Set.mem_setOf, List.forall_mem_map] at k
    cases b
    · exact (t.sub m).2 ((idem_smul_eq_zero ..).2 fun f => k.2 f (by simp [ends]))
    · exact (t.sub m).1 ((idem_smul_eq_zero ..).2 fun f => k.1 f (by simp [ends]))
  let K : (List (V × Bool) → R) →+ R := .ofMapSub (fun c => prism (·, false) (·, true) c s) fun _ _ => ArtinSoluble.Z.K.prism_sub ..
  have : ab (tot p (Prod.map f id) g (n + 1) ε x) s U =
      K (cob (x · U) + (ε : ℤ) • alt p (s.length + n) fun j t => x (t.map (Prod.map f^[j] id)) (g^[j] U)) := prism_eq fun t l => by
    rw [tot_apply, alt_mod (m := s.length + n) (by omega)]; simp [alt_apply, Units.smul_def]
  rw [this, map_add, map_zsmul, map_alt, tot_apply]
  simp only [ab_map]
  simp [ab, ArtinSoluble.Z.K.cob_prism, z, K, Units.smul_def, add_comm]

end
variable [Group Γ] [Group Γ₀] {ρ : Γ →* GL J E} {ι : Γ₀ →* Γ} {φ : Γ →* Γ}

theorem exists_extend (inj : Injective ι) {k₀} (m : k₀ ∈ endCo P χ (· * ·) (ρ.comp ι)) :
    ∃ k ∈ endCo P χ (· * ·) ρ, (fun s => k (s.map (Prod.map ι id))) = k₀ := by
  obtain ⟨k, km, ke⟩ := exists_ext (P := P) (χ := χ) (a := fun γ : Γ => Prod.map (γ * ·) id) (ρ := ρ) (F := (ends E J ·.2))
    (x := fun s => k₀ (s.map (Prod.map (invFun ι) id))) Prod.fst (fun _ _ => rfl) (fun _ _ _ => Prod.ext (mul_assoc ..).symm rfl)
    (fun _ => Prod.ext (one_mul _) rfl) (fun _ _ => ends_map ..) fun s => by simpa [comp_def] using m.2.1 (s.map (Prod.map (invFun ι) id))
  refine ⟨k, km, funext₂ fun s U => (sub_eq_zero.1 ?_).symm⟩
  refine zero_of_head Prod.fst (fun _ _ => rfl)
    (sub_mem m (comap_mem km (Prod.map ι id) ι (fun _ => rfl) (fun _ _ => Prod.ext (map_mul ι ..) rfl) fun _ => rfl)) fun γ v t o _ => ?_
  rw [Pi.sub_apply, List.map_cons, ke _ _ (by simp [o]), ← List.map_cons, List.map_map, Prod.map_comp_map, invFun_comp inj]; simp

theorem localize (inj : Injective ι) (fix : ∀ γ, φ γ = γ ↔ γ ∈ Set.range ι) (hφ : φ^[p] = id) (hτ : τ ^ p = 1) (hρ : ∀ γ, ρ (φ γ) = τ * ρ γ * τ⁻¹)
    {b} (bm : b ∈ endCo P χ (· * ·) ρ) (cl : tot p (Prod.map φ id) (mv P τ) n 1 b = 0) {k₀} (m : k₀ ∈ endCo P χ (· * ·) (ρ.comp ι))
    (z : ∀ s, s.length < ℓ → tot p id (mv P τ) (n + 1) (-1) k₀ s = b (s.map (Prod.map ι id))) :
    ∃ k ∈ endCo P χ (· * ·) ρ, (∀ s, ℓ < s.length → k s = 0) ∧ (∀ s, s.length < ℓ → tot p (Prod.map φ id) (mv P τ) (n + 1) (-1) k s = b s) ∧
      ∀ s, s.length = ℓ → tot p (Prod.map φ id) (mv P τ) (n + 1) (-1) k (s.map (Prod.map ι id)) = tot p id (mv P τ) (n + 1) (-1) k₀ s := by
  have C := isClass_end P χ (· * ·) ρ hφ hτ φ (map_mul φ) hρ
  obtain ⟨k', km', ke⟩ := exists_extend inj m
  obtain ⟨k, km, k1, k0⟩ := C.cut km' (· ≤ ℓ)
  have res (s : List (Γ₀ × Bool)) (l : s.length ≤ ℓ) :
      tot p (Prod.map φ id) (mv P τ) (n + 1) (-1) k (s.map (Prod.map ι id)) = tot p id (mv P τ) (n + 1) (-1) k₀ s := by
    rw [← ke, tot_map (f := Prod.map φ id) (f' := id) (u := Prod.map ι (@id Bool)) fun v => Prod.ext ((fix _).2 ⟨v.1, rfl⟩).symm rfl,
      ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    exact tot_null (fun t _ e => sub_eq_zero.2 (k1 t (by simp at e; omega))) fun _ => sub_eq_zero.2 (k1 _ (by simpa))
  let q (s : List (Γ × Bool)) := s.map fun v => s.map fun w => v.1⁻¹ * w.1
  have fq (s) : (q s).map (List.map φ) = q s ↔ ∀ v ∈ s, ∀ w ∈ s, v.1⁻¹ * w.1 ∈ Set.range ι := by
    simp only [q, List.map_map, List.map_inj_left, Function.comp_apply, fix]
  have ym := sub_mem bm (C.tot_mem (n := n + 1) (ε := -1) km)
  obtain ⟨h, hm, hl, hf, he⟩ := C.kill (ℓ := ℓ) (n := n) (ε := 1) ym q (F := List.map (List.map φ)) (by simp [list_iterate, hφ])
    (fun s => by simp [q]) (piece_mem q (by simp [q, mul_assoc])) (fun s t l e => (fq t).2 fun v a w b => (fq s).1 e v (l a) w (l b))
    fun s l => ⟨by rw [map_sub, cl, tot_tot C.hf C.hg]; simp, fun e => by
      by_cases ne : s = []; exact ne ▸ ym.1
      obtain ⟨v, m⟩ := s.exists_mem_of_ne_nil ne
      obtain ⟨t, ht⟩ : s.map (Prod.map (v.1⁻¹ * ·) id) ∈ Set.range (List.map (Prod.map ι id)) := by
        rw [Set.range_list_map, Set.range_prodMap]; exact List.forall_mem_map.2 fun w a => ⟨(fq s).1 e v m w a, _, rfl⟩
      have lt : t.length = s.length := by simpa using congrArg List.length ht
      ext U
      rw [← ym.2.2 v.1⁻¹, ← ht, Pi.sub_apply, res t (by omega), z t (by omega)]; simp⟩
  refine ⟨h + k, add_mem hm km, fun s l => by simp [hl s l.le, k0 s l.not_ge], fun s l => by simp [he s l], fun s l => ?_⟩
  rw [map_add, Pi.add_apply, res s l.le, hf, zero_add]
  simp only [fq, List.forall_mem_map]; exact fun v _ w _ => ⟨v.1⁻¹ * w.1, by simp⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
