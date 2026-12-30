import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.LeadingTerm
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.Localization
noncomputable section
open scoped Classical
open Function Matrix
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron
open ArtinSoluble.Z.K (Af Pl idem cob prism)
variable {p : ℕ} [Fact p.Prime] {E J J₀ R : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₀] [DecidableEq J₀] [CommRing R]
  {Γ Γ₀ G : Type} [Group Γ] [Group Γ₀] [Group G] {P : Set (Pl E)} {χ : Eˣ →* R} (e : J₀ × ZMod p ≃ J)

theorem diagonalSubmodule_ends (a) : dgF e (ends E J₀ a) = ends E J a := by
  refine Submodule.ext fun v => (mem_diagonalSubmodule e).trans ?_
  cases a
  exacts [⟨fun h => sl_ext e h, fun h k => congrArg (sl e k) h⟩, ⟨fun _ => trivial, fun _ _ => trivial⟩]

theorem exists_abs [Nonempty J₀] (ch : (p : R) = 0) (odd : Odd p) {μ c c₀} (hc : (lin J P χ).IsCocycle (Fintype.card J) c) (sy : HasSymbol P μ c)
    (h₀ : (lin J₀ P (χ ^ p)).IsCocycle (Fintype.card J₀) c₀) (sy₀ : HasSymbol P (μ ^ p) c₀) (un : ∃ U, IsTest (punct P) U ∧ IsUnit (μ U))
    (ρ : Γ →* GL J E) (ρ₀ : Γ₀ →* GL J₀ E) (ι : Γ₀ →* Γ) (φ : Γ →* Γ) (inj : Injective ι) (fix : ∀ γ, φ γ = γ ↔ γ ∈ Set.range ι) (hφ : φ^[p] = id)
    (hρ : ∀ γ, ρ (φ γ) = tau E e * ρ γ * (tau E e)⁻¹) (hι : ∀ γ, dg e (ρ₀ γ) = ρ (ι γ)) {σ : G} (o : orderOf σ = p) (t : G → GL J E)
    (ht : ∀ g, t (σ * g) = tau E e * t g) :
    ∃ κ : ℤ, IsUnit (κ : R) ∧ ∃ B ∈ endCo P χ (· * ·) ρ, ∃ H ∈ endCo P χ (fun γ => Prod.map (γ * ·) (@id G)) ρ,
      (∀ s, s.length ∉ Set.Icc (Fintype.card J₀) (Fintype.card J) → ab B s = 0) ∧
      (∀ s, s.length + 1 ∉ Set.Icc (Fintype.card J₀) (Fintype.card J) → ab H s = 0) ∧
      (∀ s U, tot p φ (mv P (tau E e)) (Fintype.card J₀) (-1) (ab B) s U = 0) ∧
      (∀ s U, IsTest (punct P) U → tot p (Prod.map φ (σ * ·)) (mv P (tau E e)) (Fintype.card J₀ + 1) 1 (ab H) s U =
        ab B (s.map Prod.fst) U - prism (·, ⊥) (·, ⊤) (c · U) (s.map fun v => ρ v.1 * t v.2)) ∧
      ∀ (s : List Γ₀) U, s.length = Fintype.card J₀ → IsTest (punct P) U → ab B (s.map ι) U = κ * prism (·, ⊥) (·, ⊤) (c₀ · (dl e ⁻¹' U)) (s.map ρ₀) := by
  have lt : Fintype.card J₀ < Fintype.card J := by
    rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card]; exact lt_mul_right Fintype.card_pos (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := exists_univ (Fintype.card J₀ + 1) ch hc (tau_order e) (det_tau e odd)
  obtain ⟨κ, uκ, k₀, m₀, e₀⟩ := hb.lead e ch odd sy h₀ sy₀ un
  obtain ⟨h, hm, hl, he⟩ := hb.htpy
  have d₀ := h₀.deg
  have d₁ := hc.deg
  generalize Fintype.card J₀ = g₀ at *
  generalize Fintype.card J = g at *
  have C := isClass_end P χ (· * ·) ρ hφ (tau_order e) φ (map_mul φ) hρ
  have C' := isClass_end (p := p) P χ (fun γ => Prod.map (γ * ·) (@id G)) ρ (f := Prod.map φ (σ * ·))
    (by funext; simp [hφ, o ▸ pow_orderOf_eq_one σ, Prod.map]) (tau_order e) φ (fun _ _ => Prod.ext (map_mul φ ..) rfl) hρ
  let u : Γ × Bool → LVx E J := Prod.map ρ (ends E J)
  let u₀ : Γ₀ × Bool → LVx E J₀ := Prod.map ρ₀ (ends E J₀)
  let u' (v : (Γ × G) × Bool) : LVx E J × GL J E := (u (v.1.1, v.2), t v.1.2)
  have su : Semiconj u (Prod.map φ id) (cj (tau E e)) := fun v => Prod.ext (hρ _) (ends_map ..)
  have au (γ v) : u (Prod.map (γ * ·) id v) = actVx (ρ γ) (u v) := Prod.ext (map_mul ρ ..) (ends_map ..)
  have bm : (fun s => b (s.map u)) ∈ endCo P χ (· * ·) ρ := comap_mem hb.mem u ρ (fun _ => rfl) au fun _ => rfl
  have bc : tot p (Prod.map φ id) (mv P (tau E e)) (g₀ + 1) 1 (fun s => b (s.map u)) = 0 := funext fun s => (tot_map su b s).trans (congrFun hb.cl _)
  have e₁ (s : List (Γ₀ × Bool)) (l : s.length ≤ g₀ + 1) : tot p id (mv P (tau E e)) (g₀ + 1 + 1) (-1) (fun s => k₀ (s.map u₀)) s =
      b ((s.map (Prod.map ι id)).map u) - κ • up P e c₀ (s.map u₀) := by
    rw [tot_map (u := u₀) .id_right, e₀ _ (by simpa), List.map_map, List.map_map]; congr 3
    exact funext fun v => Prod.ext (hι _) (diagonalSubmodule_ends e v.2)
  obtain ⟨k, km, kl, kz, ke⟩ := localize (ℓ := g₀ + 1) inj fix hφ (tau_order e) hρ bm bc
    (comap_mem m₀ u₀ ρ₀ (fun v => diagonalSubmodule_ends e v.2) (fun _ _ => Prod.ext (map_mul ρ₀ ..) (ends_map ..)) hι) fun s l => by
      rw [e₁ s l.le]; ext U; simp [up, d₀ (s.map u₀) (by simpa using l.ne)]
  obtain ⟨B, hB⟩ : ∃ B, B = (fun s => b (s.map u)) - tot p (Prod.map φ id) (mv P (tau E e)) (g₀ + 1 + 1) (-1) k := ⟨_, rfl⟩
  have Bm : B ∈ endCo P χ (· * ·) ρ := hB ▸ sub_mem bm (C.tot_mem km)
  have B0 (s : List (Γ × Bool)) (l : s.length < g₀ + 1) : B s = 0 := by simp [hB, kz s l]
  have nz (s : List (LVx E J)) (l : s.length ≠ g + 1) : nm P c s = 0 := by ext; simp [nm, d₁ s l]
  obtain ⟨H, Hm, Hl, He⟩ : ∃ H ∈ endCo P χ (fun γ => Prod.map (γ * ·) (@id G)) ρ, (∀ s, g + 1 ≤ s.length → H s = 0) ∧
      ∀ s, tot p (Prod.map (Prod.map φ (σ * ·)) id) (mv P (tau E e)) (g₀ + 1 + 1) (-1) H s =
        nm P c (s.map fun v => (ρ v.1.1 * t v.1.2, ends E J v.2)) - B (s.map (Prod.map Prod.fst id)) := by
    refine ⟨_, sub_mem (comap_mem km (Prod.map Prod.fst id) id (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl)
      (comap_mem hm u' ρ (fun _ => rfl) (fun γ v => Prod.ext (au γ (v.1.1, v.2)) rfl) fun _ => rfl), fun s l => ?_, fun s => ?_⟩
    · rw [Pi.sub_apply, kl _ (by simp; omega), hl _ (by simpa), sub_zero]
    have a : Semiconj u' (Prod.map (Prod.map φ (σ * ·)) id) (Prod.map (cj (tau E e)) (tau E e * ·)) := fun v => Prod.ext (su (v.1.1, v.2)) (ht _)
    have a' : Semiconj (Prod.map Prod.fst (@id Bool)) (Prod.map (Prod.map φ (σ * ·)) id) (Prod.map φ id) := fun _ => rfl
    rw [map_sub, Pi.sub_apply, tot_map a, tot_map a', ← sub_eq_of_eq_add' (he _), hB]
    simp only [Pi.sub_apply, List.map_map, sub_sub_eq_add_sub]; rw [add_comm]; rfl
  obtain ⟨w, wm, wl, -, we⟩ := C'.kill (ℓ := g₀) (n := g₀ + 1 + 1) (ε := -1) Hm (List.map (·.1.2)) (F := List.map (σ * ·))
    (by simp [list_iterate, o ▸ pow_orderOf_eq_one σ]) (fun s => by simp) (piece_mem _ (by simp))
    (fun s t l => by simp only [List.map_map, List.map_inj_left]; exact fun h v m => h v (l m)) fun s l =>
    ⟨by rw [He, nz _ (by simp; omega), B0 _ (by simp; omega), sub_zero], fun f => by
      cases s with
      | nil => exact Hm.1
      | cons v s => exact absurd (o.symm.trans (orderOf_eq_one_iff.2 (mul_eq_right.1 (List.cons.inj f).1))) (Fact.out : p.Prime).ne_one⟩
  have Hm' := sub_mem Hm (C'.tot_mem (n := g₀ + 1 + 1 + 1) (ε := - -1) wm)
  refine ⟨κ, uκ, B, Bm, _, Hm', fun s l => ab_zero fun r lr => ?_, fun s l => ab_zero fun r lr => ?_, fun s U => ?_, fun s U tU => ?_, fun s U l tU => ?_⟩
  · rw [Set.mem_Icc] at l
    by_cases a : r.length < g₀ + 1; exact B0 r a
    obtain ⟨r, rfl⟩ := ((Prod.fst_surjective (β := G)).prodMap surjective_id).list_map r
    rw [List.length_map] at lr a
    have := He r
    rwa [tot_high Hl (by omega), nz _ (by simp; omega), zero_sub, zero_eq_neg] at this
  · rw [Set.mem_Icc] at l
    by_cases a : r.length < g₀
    · rw [Pi.sub_apply, we r a, sub_self]
    · rw [Pi.sub_apply, tot_high wl (by omega), Hl r (by omega), sub_self]
  · rw [ab_tot Bm, hB, map_sub, bc, tot_tot C.hf C.hg, ab_zero (by simp)]; simp
  · refine Eq.trans (ab_tot (ε := -1) Hm' _ _ s U) ?_
    rw [map_sub, tot_tot C'.hf C'.hg, sub_zero, ab_map]
    simp only [ab, He, Pi.sub_apply, ArtinSoluble.Z.K.prism_sub, neg_sub, nm, if_pos tU]
    rw [prism_pre, prism_post _ _ _ (c · U)]; rfl
  · rw [ab_map, prism_pre, prism_mul]
    refine .trans (prism_eq fun r lr => ?_) (prism_post (·, false) (·, true) u₀ _ s)
    simp [hB, ke r (by omega), e₁ r (by omega), up, tU]

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
