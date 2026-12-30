import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.LetterChains

open Fintype
noncomputable section
namespace HeightLimitLattices.Ending
open AbcFoundations HCone

variable {A : Arith} {Ω R S Lo Cs : Type} {I : ℕ}

abbrev K2 {H : Type} (lo : Ω → Lo) (h : Ω → Fin I → H) (y : Ω → Fin I → S) (p q : ℕ) : Setoid Ω :=
  K3 lo h y (fun _ _ => ()) p q q

theorem K2_iff {H : Type} (lo : Ω → Lo) (h : Ω → Fin I → H) (y : Ω → Fin I → S) (p q : ℕ) (ω ω') :
    K2 lo h y p q ω ω' ↔ lo ω = lo ω' ∧ (∀ j : Fin I, j.1 < p → h ω j = h ω' j) ∧
      ∀ j : Fin I, j.1 < q → y ω j = y ω' j :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun _ _ => rfl⟩⟩

theorem lt_succ_iff' {P : Fin I → Prop} (b : Fin I) :
    (∀ j : Fin I, j.1 < b.1 + 1 → P j) ↔ (∀ j : Fin I, j.1 < b.1 → P j) ∧ P b :=
  ⟨fun h => ⟨fun j l => h j (by omega), h b (by omega)⟩, fun h j l => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | l
    · exact h.1 j l
    · exact (Fin.ext l : j = b) ▸ h.2⟩

theorem K2_succ {H : Type} (lo : Ω → Lo) (h : Ω → Fin I → H) (y : Ω → Fin I → S) (b : Fin I) (ω ω') :
    K2 lo h y (b + 1) b ω ω' ↔ K2 lo h y b b ω ω' ∧ h ω b = h ω' b := by
  rw [K2_iff, K2_iff, lt_succ_iff']; tauto

theorem chain [Fintype Ω] [Fintype Lo] [Fintype S] [Fintype Cs] {H : Type} [Fintype H] (Ps : PartitionPartySystem A Ω)
    (lo : Ω → Lo) (h : Ω → Fin I → H) (y : Ω → Fin I → S) (c : Ω → Cs)
    (hu : Unif fun ω => (lo ω, h ω, y ω, c ω)) :
    Ps.F (Setoid.ker fun ω => (h ω, c ω)) ⊞₂ boxSum (fun n => Ps.F (K2 lo h y n n)) I =
      Ps.F (Setoid.ker c) ⊞₂ boxSum (fun n => Ps.F (K2 lo h y (n + 1) n)) I := by
  refine (flat5 Ps lo h y (fun _ _ => ()) c ?_).1
  exact unif_bij hu (e := fun t => (t.1, t.2.1, t.2.2.1, fun _ : Fin I => (), t.2.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.2), fun _ => rfl, fun _ => rfl⟩)

section Lin
variable [CommRing S] {η : R → S} {ρ₁ : R} {u : S}
def gg (η : R → S) (ρ₁ : R) (u : S) (v : R → S) : {ρ // ρ ≠ ρ₁} → S := fun ρ => v ρ - η ρ * u * v ρ₁
theorem gg_iff (v v' : R → S) : v = v' ↔ v ρ₁ = v' ρ₁ ∧ gg η ρ₁ u v = gg η ρ₁ u v' := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext fun ρ => ?_⟩
  by_cases e : ρ = ρ₁
  · exact e ▸ h.1
  · have := congrFun h.2 ⟨ρ, e⟩
    simp only [gg, h.1] at this
    exact sub_left_inj.1 this
theorem gg_add (hu : u * η ρ₁ = 1) (v : R → S) (t : S) : gg η ρ₁ u (fun ρ => v ρ + η ρ * t) = gg η ρ₁ u v := by
  funext ρ
  simp only [gg]
  linear_combination (-(η ρ * t)) * hu
theorem cancel (hu : u * η ρ₁ = 1) {a a' t t' : S} (h : a = a') : a + η ρ₁ * t = a' + η ρ₁ * t' ↔ t = t' :=
  ⟨fun e => by linear_combination u * e - u * h - (t - t') * hu, fun e => by rw [h, e]⟩
end Lin

theorem letters [Fintype Ω] [Fintype R] [Fintype Lo] [Fintype S] [CommRing S] [Fintype Cs] (Ps : PartitionPartySystem A Ω)
    (lo lo' : Ω → Lo) (h h' : Ω → Fin I → R → S) (y : Ω → Fin I → S) (c : Ω → Cs) (η : R → S)
    (hu : Unif fun ω => (lo ω, h ω, y ω, c ω)) (hu' : Unif fun ω => (lo' ω, h' ω, y ω, c ω))
    (hI : ∀ b < I, K2 lo' h' y b b = K2 lo h y b b)
    (hJ : ∀ (b : Fin I) ω ω', K2 lo h y b b ω ω' → ∀ ρ,
      h' ω b ρ - h' ω' b ρ = h ω b ρ - h ω' b ρ + η ρ * (y ω b - y ω' b))
    (Pi : A.M.F) (hP : Pi = boxSum (fun n => Ps.F (K2 lo h y n n)) I) :
    (η = 0 → Ps.F (Setoid.ker fun ω => (h ω, c ω)) ⊞₂ Pi = Ps.F (Setoid.ker fun ω => (h' ω, c ω)) ⊞₂ Pi) ∧
    ((∃ ρ, IsUnit (η ρ)) → dist (Ps.F (Setoid.ker fun ω => (h ω, c ω)) ⊞₂ Pi)
      (Ps.F (Setoid.ker fun ω => (h' ω, c ω)) ⊞₂ Pi) ^ 2 = 2 * I * Real.log (card S)) := by
  classical
  have hP' : Pi = boxSum (fun n => Ps.F (K2 lo' h' y n n)) I :=
    hP.trans (boxSum_congr I fun b l => by rw [hI b l])
  have e₁ := chain Ps lo h y c hu
  have e₂ := chain Ps lo' h' y c hu'
  rw [← hP] at e₁
  rw [← hP'] at e₂
  have J' : ∀ (b : Fin I) ω ω', K2 lo' h' y (b + 1) b ω ω' ↔ K2 lo h y b b ω ω' ∧
      (fun ρ => h ω b ρ + η ρ * y ω b) = fun ρ => h ω' b ρ + η ρ * y ω' b := fun b ω ω' => by
    rw [K2_succ, hI b b.2]
    refine and_congr_right fun k => ?_
    rw [funext_iff, funext_iff]
    exact forall_congr' fun ρ => ⟨fun e => by linear_combination e - hJ b ω ω' k ρ,
      fun e => by linear_combination e + hJ b ω ω' k ρ⟩
  rw [e₁, e₂]
  constructor
  · rintro rfl
    congr 1
    refine boxSum_congr I fun b l => congrArg Ps.F (Setoid.ext fun ω ω' => ?_)
    refine (K2_succ lo h y ⟨b, l⟩ ω ω').trans (.trans ?_ (J' ⟨b, l⟩ ω ω').symm)
    simp
  · rintro ⟨ρ₁, hρ⟩
    obtain ⟨u, hu₁⟩ := hρ.exists_left_inv
    have un : Unif fun ω => (lo ω, fun j => h ω j ρ₁, fun j => h ω j ρ₁ + η ρ₁ * y ω j,
        fun j => gg η ρ₁ u (h ω j), c ω) := by
      refine unif_bij hu (e := fun t => (t.1, fun j => t.2.1 j ρ₁, fun j => t.2.1 j ρ₁ + η ρ₁ * t.2.2.1 j,
        fun j => gg η ρ₁ u (t.2.1 j), t.2.2.2)) ⟨?_, ?_⟩
      · rintro ⟨l, a, b, d⟩ ⟨l', a', b', d'⟩ e
        simp only [Prod.mk.injEq] at e ⊢
        obtain ⟨e1, e2, e3, e4, e5⟩ := e
        exact ⟨e1, funext fun j => (gg_iff _ _).2 ⟨congrFun e2 j, congrFun e4 j⟩,
          funext fun j => (cancel hu₁ (congrFun e2 j)).1 (congrFun e3 j), e5⟩
      · rintro ⟨l, a, b, g, d⟩
        refine ⟨(l, fun j ρ => if e : ρ = ρ₁ then a j else g j ⟨ρ, e⟩ + η ρ * u * a j,
          fun j => u * (b j - a j), d), ?_⟩
        simp only [Prod.mk.injEq, dif_pos, true_and, and_true]
        refine ⟨funext fun j => by linear_combination (b j - a j) * hu₁, funext fun j => funext fun ρ => ?_⟩
        simp [gg, ρ.2]
    have key := (flat5 Ps _ _ _ _ _ un).2
    have base : ∀ (b : ℕ) ω ω', K2 lo h y b b ω ω' ↔ K3 lo (fun ω j => h ω j ρ₁)
        (fun ω j => h ω j ρ₁ + η ρ₁ * y ω j) (fun ω j => gg η ρ₁ u (h ω j)) b b b ω ω' := fun b ω ω' => by
      rw [K2_iff]
      exact ⟨fun k => ⟨k.1, fun j l => by simp only [k.2.1 j l], fun j l => by simp only [k.2.1 j l, k.2.2 j l],
          fun j l => by simp only [k.2.1 j l]⟩,
        fun k => ⟨k.1, fun j l => (gg_iff _ _).2 ⟨k.2.1 j l, k.2.2.2 j l⟩,
          fun j l => (cancel hu₁ (k.2.1 j l)).1 (k.2.2.1 j l)⟩⟩
    rw [show 2 * I * Real.log (card S) = I * (Real.log (card S) + Real.log (card S)) by ring, ← key]
    congr 3
    · refine boxSum_congr I fun b l => congrArg Ps.F (Setoid.ext fun ω ω' => ?_)
      refine (K2_succ lo h y ⟨b, l⟩ ω ω').trans ?_
      rw [base, gg_iff (η := η) (ρ₁ := ρ₁) (u := u)]
      exact ⟨fun k => ⟨k.1.1, (lt_succ_iff' ⟨b, l⟩).2 ⟨k.1.2.1, k.2.1⟩, k.1.2.2.1,
          (lt_succ_iff' ⟨b, l⟩).2 ⟨k.1.2.2.2, k.2.2⟩⟩,
        fun k => have a := (lt_succ_iff' ⟨b, l⟩).1 k.2.1; have g := (lt_succ_iff' ⟨b, l⟩).1 k.2.2.2
          ⟨⟨k.1, a.1, k.2.2.1, g.1⟩, a.2, g.2⟩⟩
    · refine boxSum_congr I fun b l => congrArg Ps.F (Setoid.ext fun ω ω' => ?_)
      refine (J' ⟨b, l⟩ ω ω').trans ?_
      rw [base, gg_iff (η := η) (ρ₁ := ρ₁) (u := u), gg_add hu₁, gg_add hu₁]
      exact ⟨fun k => ⟨k.1.1, k.1.2.1, (lt_succ_iff' ⟨b, l⟩).2 ⟨k.1.2.2.1, k.2.1⟩,
          (lt_succ_iff' ⟨b, l⟩).2 ⟨k.1.2.2.2, k.2.2⟩⟩,
        fun k => have a := (lt_succ_iff' ⟨b, l⟩).1 k.2.2.1; have g := (lt_succ_iff' ⟨b, l⟩).1 k.2.2.2
          ⟨⟨k.1, k.2.1, a.1, g.1⟩, a.2, g.2⟩⟩

end HeightLimitLattices.Ending
