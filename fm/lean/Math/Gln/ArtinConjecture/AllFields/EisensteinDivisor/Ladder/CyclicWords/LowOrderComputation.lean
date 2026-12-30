import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.CyclicCutIndependence
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Low
open IsLocalRing
variable {n : ℕ} {R S Γ Λ M : Type} [CommRing R] [CommRing S] [Monoid Γ] [DecidableEq Λ] [Fintype M] [DecidableEq M]
  {𝒟 : Fields R} {x : ConeRepresentation n Γ R}

section
variable {X : Set Γ} {ℓ : Λ → Γ} {D : Λ → Full n → Derivation ℤ R R}

theorem exists_field (hD : IsDual 𝒟 x X ℓ D) {α : M → Λ} (hα : α.Injective) (Y : M → Cone n (0 : R)) :
    ∃ ξ ∈ 𝒟.S, (∀ F, ξ F = ∑ m, ∑ c : Full n, (Y m).m c.1 c.2 * D (α m) c F) ∧ (∀ m, der ξ (x (ℓ (α m))) = Y m) ∧
      ∀ g, (∀ m, g ∈ without X ℓ (α m)) → der ξ (x g) = 0 := by
  have sum : ∀ {J : Type} [Fintype J] (E : J → Derivation ℤ R R) (F : R), (∑ j, E j) F = ∑ j, E j F := fun E F =>
    map_sum (⟨⟨fun ξ => ξ F, rfl⟩, fun _ _ => rfl⟩ : Derivation ℤ R R →+ R) E _
  have h : ∀ F, (∑ m, ∑ c : Full n, (Y m).m c.1 c.2 • D (α m) c) F =
      ∑ m, ∑ c : Full n, (Y m).m c.1 c.2 * D (α m) c F := fun F => by
    simp only [sum, Derivation.smul_apply, smul_eq_mul]
  refine ⟨_, sum_mem fun m _ => sum_mem fun c _ => 𝒟.S.smul_mem _ (hD.mem _ _), h,
    fun m => der_eq_iff.2 fun i k => ?_, fun g hg => der_eq_iff.2 fun i k => ?_⟩
  · rw [h]; simp [d_letter hD, hα.eq_iff, ite_and]
  · rw [h]; simp [fun m c => der_eq_iff.1 (der_without hD (hg m) c)]

def sc (β γ : R) (y : Cone n (0 : R)) : Cone n (0 : R) :=
  ⟨Matrix.of fun i k => (if Same i k then 0 else if k = Fin.last n then β else γ) * y.m i k⟩

theorem exists_fields (hD : IsDual 𝒟 x X ℓ D) (hu : ∀ g, IsUnit (x g)) {α β : M → Λ} (hα : α.Injective)
    (hβ : β.Injective) (hne : ∀ m m', α m ≠ β m') (P : M → Γ) (hPα : ∀ m m', P m ∈ without X ℓ (α m'))
    (hPβ : ∀ m m', P m ∈ without X ℓ (β m')) (φ : R →+* S) (lam : S) :
    ∃ ξ ∈ 𝒟.S, ∃ η ∈ 𝒟.S, (∀ m, Scales ξ 1 0 (x (P m * ℓ (α m) * ℓ (β m)))) ∧
      (∀ m, Scales η 0 1 (x (P m * ℓ (α m) * ℓ (β m)))) ∧
      ∀ F F', (∀ m m' (r s : Fin n), φ (D (α m) (r.castSucc, Fin.last n) (D (β m') (Fin.last n, s.castSucc) F)) =
          lam * φ (D (α m) (r.castSucc, Fin.last n) (D (β m') (Fin.last n, s.castSucc) F'))) →
        φ (ξ (η F)) = lam * φ (ξ (η F')) := by
  have hY : ∀ m, ∃ Y, Off Not Y ∧ x (P m) * Y * x (ℓ (β m)) = sc 1 0 (x (P m * ℓ (α m) * ℓ (β m))) := fun m => by
    obtain ⟨u, hu1⟩ := hu (P m)
    obtain ⟨v, hv1⟩ := hu (ℓ (β m))
    generalize x (P m * ℓ (α m) * ℓ (β m)) = y
    have : Off Not (sc 1 0 y) := by rintro i k (h | h) <;> simp [sc, h]
    exact ⟨_, (this.mul_left ↑u⁻¹).mul_right ↑v⁻¹, by simp [← hu1, ← hv1, mul_assoc]⟩
  have hZ : ∀ m, ∃ Z, Off (fun p => p) Z ∧ x (P m * ℓ (α m)) * Z = sc 0 1 (x (P m * ℓ (α m) * ℓ (β m))) := fun m => by
    obtain ⟨u, hu1⟩ := hu (P m * ℓ (α m))
    generalize x (P m * ℓ (α m) * ℓ (β m)) = y
    have : Off (fun p => p) (sc 0 1 y) := by rintro i k (h | h) <;> simp [sc, h]
    exact ⟨_, this.mul_left ↑u⁻¹, by rw [← hu1]; simp⟩
  choose Y oY hY using hY
  choose Z oZ hZ using hZ
  obtain ⟨ξ, hξ, ξF, ξ1, ξ0⟩ := exists_field hD hα Y
  obtain ⟨η, hη, ηF, η1, η0⟩ := exists_field hD hβ Z
  have lm : ∀ {a a'}, a ≠ a' → ℓ a ∈ without X ℓ a' := fun h => Submonoid.subset_closure (.inr ⟨_, h, rfl⟩)
  have e1 : ∀ m, der ξ (x (P m * ℓ (α m))) = x (P m) * Y m := fun m => by
    rw [map_mul, der_mul, ξ0 _ (hPα m), ξ1, zero_mul, zero_add]
  have sξ : ∀ m, der ξ (x (P m * ℓ (α m) * ℓ (β m))) = sc 1 0 (x (P m * ℓ (α m) * ℓ (β m))) := fun m => by
    rw [← hY, map_mul, der_mul, e1, ξ0 _ fun m' => lm (hne m' m).symm, mul_zero, add_zero]
  have sη : ∀ m, der η (x (P m * ℓ (α m) * ℓ (β m))) = sc 0 1 (x (P m * ℓ (α m) * ℓ (β m))) := fun m => by
    rw [← hZ, map_mul, der_mul, η1, η0 _ fun m' => mul_mem (hPβ m m') (lm (hne m m')), zero_mul, zero_add]
  have ξZ : ∀ m, der ξ (Z m) = 0 := fun m => by
    have h := congrArg (der ξ) (hZ m)
    rw [der_mul, e1, ((oY m).mul_left _).mul_eq_zero (oZ m), zero_add] at h
    refine (hu (P m * ℓ (α m))).mul_right_eq_zero.1 (h.trans (der_eq_iff.2 fun i k => ?_))
    have := der_eq_iff.1 (sξ m) i k
    generalize x (P m * ℓ (α m) * ℓ (β m)) = y at this
    simp only [sc, Matrix.of_apply] at this ⊢
    split_ifs at this ⊢ <;> simp [this]
  refine ⟨ξ, hξ, η, hη, fun m => der_eq_iff.1 (sξ m), fun m => der_eq_iff.1 (sη m), fun F F' hF => ?_⟩
  simp only [ηF, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun ⟨i', k'⟩ _ => ?_
  by_cases h' : Same i' k' ∨ k' = Fin.last n
  · simp [oZ m' i' k' h']
  obtain rfl : i' = Fin.last n := by unfold Same at h'; tauto
  obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 (not_or.1 h').2
  rw [Derivation.leibniz, Derivation.leibniz, der_eq_iff.1 (ξZ m')]
  simp only [Cone.zero_m, Matrix.zero_apply, smul_eq_mul, mul_zero, add_zero, map_mul, ξF, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ⟨i, k⟩ _ => ?_
  by_cases h : Same i k ∨ ¬ k = Fin.last n
  · simp [oY m i k h]
  obtain rfl : k = Fin.last n := not_not.1 (not_or.1 h).2
  obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last n by simpa [Same] using h)
  rw [hF]; ring
end

theorem d_e0 {ξ : Derivation ℤ R R} {β γ : R} {g h : Option (Levi n) → Γ} (hg : ∀ k, Scales ξ β γ (x (g k)))
    (hh : ∀ k, Scales ξ β γ (x (h k))) : ξ (e0 x g h) = (β + γ) * e0 x g h := by
  have l : ∀ {g}, Scales ξ β γ (x g) → ∀ a, ξ (levi x g a) = 0 := fun h a => by
    simpa [a.2, levi] using h a.1.1 a.1.2
  rw [e0, d_onRel ξ (fun k => l (hg k)) fun k => l (hh k), onRel_eq, onRel_eq, ← bil_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => congrArg _ ?_
  simp only [Cone.cross, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h1
  · simp
  have h2 : ¬ Same k i := fun h => h1 (Iff.symm h)
  rw [Derivation.leibniz, hg a i k, hh a' k i, if_neg h1, if_neg h2, smul_eq_mul, smul_eq_mul]
  unfold Same at h1
  split_ifs <;> first | (exfalso; tauto) | ring

theorem phi_eq {q : Quad n Γ} {G} (hΦ : Effaced 𝒟 x q.members 2 (phi x G q)) {ξ η} (hξ : ξ ∈ 𝒟.S) (hη : η ∈ 𝒟.S)
    (sξ : ∀ a s i, Scales ξ 1 0 (x (q a s i))) (sη : ∀ a s i, Scales η 0 1 (x (q a s i))) :
    phi x G q = phi x (fun g h => ξ (η (G g h))) q := by
  have key : ∀ {ξ} {β γ : R} {G}, Effaced 𝒟 x q.members 2 (phi x G q) → ξ ∈ 𝒟.S → β + γ = 1 →
      (∀ a s i, Scales ξ β γ (x (q a s i))) → phi x G q = phi x (fun g h => ξ (G g h)) q := by
    intro ξ β γ G hΦ hξ h1 sξ
    have := hΦ ξ hξ β γ (by rintro _ ⟨a, s, i, rfl⟩; apply sξ)
    simp only [phi, map_sub, Derivation.leibniz, fun a => d_e0 (sξ a false) (sξ a true), h1, smul_eq_mul,
      Nat.cast_ofNat] at this ⊢
    linear_combination -this
  have h1 := key hΦ hη (zero_add 1) sη
  exact h1.trans (key (h1 ▸ hΦ) hξ (add_zero 1) sξ)

abbrev NonFrameLetter (n : ℕ) := Fin 4 ⊕ Bool × Bool × Option (Levi n) × Bool
set_option synthInstance.maxSize 512 in
instance : DecidableEq (NonFrameLetter n) := inferInstance
def pre (n : ℕ) (s : Bool) : List (NonFrameLetter n) := if s then [] else List.ofFn .inl
def own (t : Bool) (m : Bool × Bool × Option (Levi n)) : NonFrameLetter n := .inr (m.1, m.2.1, m.2.2, t)
def member (a s : Bool) (k : Option (Levi n)) : List (NonFrameLetter n) := pre n s ++ [own false (a, s, k)] ++ [own true (a, s, k)]

@[simp] theorem own_notMem_pre (t s m) : own t m ∉ pre n s := by cases s <;> simp [pre, own]
@[simp] theorem own_eq_own_iff {t t' m m'} : (own t m : NonFrameLetter n) = own t' m' ↔ t = t' ∧ m = m' := by
  simp only [own, Sum.inr.injEq, Prod.ext_iff]; tauto

theorem member_prod (ℓ : LowLetters n → Γ) (a s k) : ((member a s k).map (ℓ ∘ .inr)).prod = lowQuad ℓ a s k := by
  cases s <;> simp [member, lowQuad, pre, own, mul_assoc]

theorem member_nodup (a s) (k k' : Option (Levi n)) : (member a s k ++ member a (!s) k').Nodup := by
  cases s <;> simp [member, pre, own]

def Second [IsLocalRing R] (x : ConeRepresentation n Γ R) (b : Γ → Γ → R) (ℓ : Λ → Γ) (D : Λ → Full n → Derivation ℤ R R)
    (u : Fin 4 → Λ) : Prop :=
  ∃ lam : ResidueField R, ∀ (i j : Λ) (v v' rest : List Λ), (List.ofFn u ++ rest).Nodup →
    IsUnit (x ((List.ofFn u ++ rest).map ℓ).prod).reg → (i :: v ++ j :: v') ~r (List.ofFn u ++ rest) →
    ∀ r s : Fin n,
      residue R (D i (r.castSucc, Fin.last n) (D j (Fin.last n, s.castSucc)
        (b ((i :: v).map ℓ).prod ((j :: v').map ℓ).prod))) =
      lam * residue R ((x (v.map ℓ).prod).m (Fin.last n) (Fin.last n) * (x (v'.map ℓ).prod).m s.castSucc r.castSucc)

theorem map_reg (φ : R →+* S) (x : ConeRepresentation n Γ R) (g) : φ (x g).reg = (x.push φ g).reg := by
  unfold Cone.reg
  rw [φ.map_det]; congr 1; ext i k
  by_cases h : i = k <;> simp [h]

theorem exists_dual {F : Type} {ℓ : F ⊕ Λ → Γ} (hℓ : Indep 𝒟 x ℓ 1) :
    ∃ D, IsDual 𝒟 x (Set.range (ℓ ∘ .inl)) (ℓ ∘ .inr) D := by
  choose D h1 h2 using fun (a : Λ) (c : Full n) =>
    hℓ (Sum.elim 0 fun a' c' => if a' = a ∧ c' = c then 1 else 0)
  exact ⟨D, h1, by rintro a c _ ⟨g, rfl⟩ c'; simp [h2], fun a c a' c' => by simp [h2]⟩

theorem words_low_of [IsLocalRing R] (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (hu : ∀ g, IsUnit (x g))
    {ℓ : LowLetters n → Γ} (hℓ : Indep 𝒟 x ℓ 1) (hr : LowReady (x.push (residue R)) ℓ)
    {b : Γ → Γ → R} (hb : IsInvForm x b) (hloc : ∀ g h, Local 𝒟 x (Set.range (ℓ ∘ .inl) ∪ {g, h}) (b g h))
    (hΦ : Effaced 𝒟 x (lowQuad ℓ).members 2 (phi x (onRel (levi x) b) (lowQuad ℓ)))
    (second : ∀ (f : Levi n → Γ) D, (∀ a, f a ∈ Set.range (ℓ ∘ .inl)) → IsUnit (frameDet (levi x) f) →
      IsDual 𝒟 x (Set.range (ℓ ∘ .inl)) (ℓ ∘ .inr) D → Second x b (ℓ ∘ .inr) D .inl) :
    residue R (phi x (onRel (levi x) b) (lowQuad ℓ)) = 0 := by
  obtain ⟨D, hD⟩ := exists_dual hℓ
  obtain ⟨σ, hσ⟩ := exists_levi_frame _ hr.frame
  have hf : IsUnit (frameDet (levi x) ((ℓ ∘ .inl) ∘ σ)) :=
    (residue_ne_zero_iff_isUnit _).1 (by rw [map_frameDet]; exact hσ)
  obtain ⟨lam, hlam⟩ := second _ D (fun a => ⟨σ a, rfl⟩) hf hD
  have H : Ctx 𝒟 x (Set.range (ℓ ∘ .inl)) ((ℓ ∘ .inl) ∘ σ) b (ℓ ∘ .inr) D :=
    ⟨fun a => ⟨σ a, rfl⟩, hf, inv_iff.1 hb, hloc, hD⟩
  have H' : Ctx 𝒟 x (Set.range (ℓ ∘ .inl)) ((ℓ ∘ .inl) ∘ σ) (fun g h => (x g).cross (x h)) (ℓ ∘ .inr) D := by
    refine ⟨H.fX, hf, inv_cross x, fun g h ξ _ h0 => ?_, hD⟩
    rw [d_cross, (der_eq_iff (y' := 0)).2 (h0 g (by simp)), (der_eq_iff (y' := 0)).2 (h0 h (by simp))]
    simp
  obtain ⟨ξ, hξ, η, hη, sξ, sη, hF⟩ := exists_fields hD hu (α := own false) (β := own true)
    (fun _ _ h => (own_eq_own_iff.1 h).2) (fun _ _ h => (own_eq_own_iff.1 h).2) (fun _ _ => by simp)
    (fun m => ((pre n m.2.1).map (ℓ ∘ .inr)).prod) (fun _ _ => word_mem (own_notMem_pre _ _ _))
    (fun _ _ => word_mem (own_notMem_pre _ _ _)) (residue R) lam
  have hq : ∀ a s k, lowQuad ℓ a s k = ((pre n s).map (ℓ ∘ .inr)).prod * (ℓ ∘ .inr) (own false (a, s, k)) *
      (ℓ ∘ .inr) (own true (a, s, k)) := fun a s k => by
    simp only [← member_prod, member, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  replace sξ : ∀ a s k, Scales ξ 1 0 (x (lowQuad ℓ a s k)) := fun a s k => hq a s k ▸ sξ (a, s, k)
  replace sη : ∀ a s k, Scales η 0 1 (x (lowQuad ℓ a s k)) := fun a s k => hq a s k ▸ sη (a, s, k)
  suffices ∀ a, residue R (ξ (η (onRel (levi x) b (lowQuad ℓ a false) (lowQuad ℓ a true)))) =
      lam * residue R (ξ (η (e0 x (lowQuad ℓ a false) (lowQuad ℓ a true)))) by
    rw [phi_eq hΦ hξ hη sξ sη]
    simp only [phi, map_sub, map_mul, this, fun a => d_e0 (sη a false) (sη a true),
      fun a => d_e0 (sξ a false) (sξ a true), zero_add, add_zero, one_mul]
    ring
  refine fun a => hF _ _ fun ⟨a₁, t, k₁⟩ m' r s => ?_
  have swap : ∀ {b}, Inv x b → onRel (levi x) b (lowQuad ℓ a false) (lowQuad ℓ a true) = onRel (levi x) b
      (fun k => ((member a t k).map (ℓ ∘ .inr)).prod) fun k => ((member a (!t) k).map (ℓ ∘ .inr)).prod := fun hb => by
    simp only [member_prod]
    cases t
    exacts [rfl, onRel_comm _ hb.symm _ _]
  rw [e0, swap H.inv, swap H'.inv]
  refine H.tuples (by simp [Same]) (by simp [Same]) H' _ lam (fun k => pre n t ++ [own false (a, t, k)])
    (fun k => [own true (a, t, k)]) (member a (!t)) (member_nodup a t) (by simp) (by simp) (by simp [member])
    fun k k' v v' hv => ?_
  obtain ⟨k, k', hv⟩ : ∃ k k', (own false (a₁, t, k₁) :: v ++ own true m' :: v') ~r
      (member a false k ++ member a true k') := by
    cases t
    exacts [⟨k, k', hv⟩, ⟨k', k, hv.trans List.isRotated_append⟩]
  obtain ⟨rest, e⟩ : ∃ rest, member a false k ++ member a true k' = List.ofFn .inl ++ rest :=
    ⟨_, by rw [member, List.append_assoc, List.append_assoc]; rfl⟩
  have nd : (member a false k ++ member a true k').Nodup := member_nodup a false k k'
  rw [secondDerivative_cross hD (hv.nodup_iff.2 nd)]
  refine hlam _ _ v v' rest (e ▸ nd) ?_ (e ▸ hv) r s
  rw [← e, List.map_append, List.prod_append, member_prod, member_prod, ← residue_ne_zero_iff_isUnit, map_reg]
  exact hr.reg a k k'

end ArtinAllFields.EisensteinLadder.Low
