import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.StableQuotient
set_option autoImplicit false
open Filter Multiset
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.A
theorem Rg.cm {n : ℕ} (R : Rg n) (a b : Multiset R.E) : R.m a b = R.m b a := by rw [← R.mo b, R.lc, R.mo, R.mo]
def Lev {n : ℕ} (R : Rg (n + 1)) (H : R.E → ℤ) : Prop := ∀ s, (∀ μ ∈ R.Φ {s}, μ 0 ≤ H s) ∧ ∃ μ ∈ R.Φ {s}, μ 0 = H s
structure Step {n : ℕ} (L : Lat (n + 1)) where
  H : L.E → ℤ
  R : Rg n
  π : Multiset L.E →+ Multiset R.E
  σ : ℤ → R.E → L.E
  lev : Lev L.toRg H
  Φπ : ∀ v k, (∀ u ∈ v, H u ≤ k) → R.Φ (π (pr H k v)) = co k (L.Φ v)
  πσ : ∀ k e, π {σ k e} = {e}
  Hσ : ∀ e, ∀ᶠ k in atTop, H (σ k e) = k
  πm : ∀ a b h k, (∀ u ∈ a, H u ≤ h) → (∀ u ∈ b, H u = k) → π (pr H (h + k) (L.m a b)) = R.m (π (pr H h a)) (π b)
  G : ∀ a h, (∀ u ∈ a, H u ≤ h) → ∀ b : Multiset R.E, ∀ᶠ k in atTop, pr H (k + h) (L.m a (b.map (σ k))) = (R.m (π (pr H h a)) b).map (σ (k + h))
  πx : π (pr H 1 L.x) = {R.o}
section
variable {n : ℕ} {R : Rg (n + 1)} {H : R.E → ℤ} (hH : Lev R H) {a b : Multiset R.E} {h k : ℤ}
include hH
theorem Lev.iff : (∀ u ∈ a, H u ≤ k) ↔ ∀ μ ∈ R.Φ a, μ 0 ≤ k := by
  refine ⟨fun h μ hμ => ?_, fun h u hu => ?_⟩
  · obtain ⟨s, hs, hμ⟩ := (mem_addMonoidHom_multiset_iff _ _ _).1 hμ
    exact ((hH s).1 μ hμ).trans (h s hs)
  · obtain ⟨μ, hμ, e⟩ := (hH u).2
    exact e ▸ h μ ((mem_addMonoidHom_multiset_iff _ _ _).2 ⟨u, hu, hμ⟩)
theorem Lev.m (ha : ∀ u ∈ a, H u ≤ h) (hb : ∀ u ∈ b, H u ≤ k) : ∀ u ∈ R.m a b, H u ≤ h + k := by
  refine hH.iff.2 fun τ hτ => ?_
  rw [R.Φm] at hτ
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := mem_convolution.1 hτ
  exact add_le_add (hH.iff.1 ha μ hμ) (hH.iff.1 hb ν hν)
omit hH in
theorem le_s (s : R.E) : ∀ u ∈ ({s} : Multiset R.E), H u ≤ H s := by simp
omit hH in
theorem pr_singleton_self (s : R.E) : pr H (H s) {s} = {s} := by simp [levelPart_singleton]
variable (R H) in
def st : Multiset R.E →+ Multiset R.E →+ Multiset R.E := lf fun s => lf fun t => pr H (H s + H t) (R.m {s} {t})
variable (R H) in
def ld : Multiset R.E →+ Multiset (Z n) := lf fun s => co (H s) (R.Φ {s})
theorem Lev.st (ha : ∀ u ∈ a, H u ≤ h) (hb : ∀ u ∈ b, H u ≤ k) : pr H (h + k) (R.m a b) = st R H (pr H h a) (pr H k b) :=
  multiset_biadditive_ext (F := fun a b => pr H (h + k) (R.m a b)) (G := fun a b => A.st R H (pr H h a) (pr H k b)) a b (by simp) (by simp) (fun a b c h1 h2 => by simp [h1, h2])
    (fun a b c h1 h2 => by simp [h1, h2]) fun s hs t ht => by
      have h1 := ha s hs; have h2 := hb t ht; have h3 := hH.m (le_s s) (le_s t)
      simp only [levelPart_singleton]
      split_ifs with p q q
      · simp [A.st, p, q]
      all_goals
        simp only [_root_.map_zero, AddMonoidHom.zero_apply]
        exact levelPart_eq_zero fun u hu => by have := h3 u hu; omega
theorem Lev.ld (ha : ∀ u ∈ a, H u ≤ k) : ld R H (pr H k a) = co k (R.Φ a) :=
  ext1 (F := (A.ld R H).comp (pr H k)) (G := (co k).comp R.Φ) a fun s hs => by
    have h1 := ha s hs
    simp only [AddMonoidHom.comp_apply, levelPart_singleton]
    split_ifs with p
    · simp [A.ld, p]
    · rw [_root_.map_zero, co_z fun μ hμ => by have := (hH s).1 μ hμ; omega]
theorem Lev.lc (a b c : Multiset R.E) : A.st R H a (A.st R H b c) = A.st R H b (A.st R H a c) := by
  have e (s t u : R.E) : A.st R H {s} (A.st R H {t} {u}) = pr H (H s + (H t + H u)) (R.m {s} (R.m {t} {u})) := by
    rw [hH.st (le_s s) (hH.m (le_s t) (le_s u)), pr_singleton_self]; simp [A.st]
  exact multiset_biadditive_ext (F := fun a b => A.st R H a (A.st R H b c)) (G := fun a b => A.st R H b (A.st R H a c)) a b (by simp) (by simp) (fun a b c h1 h2 => by simp [h1, h2])
    (fun a b c h1 h2 => by simp [h1, h2]) fun s _ t _ => ext1 (F := (A.st R H {s}).comp (A.st R H {t})) (G := (A.st R H {t}).comp (A.st R H {s})) c fun u _ => by
      simp only [AddMonoidHom.comp_apply, e]; rw [R.lc, add_left_comm]
theorem Lev.o : H R.o = 0 := by
  obtain ⟨μ, hμ, e⟩ := (hH R.o).2
  rw [R.Φo, mem_singleton] at hμ
  rw [← e, hμ]; rfl
theorem Lev.so (a : Multiset R.E) : A.st R H a {R.o} = a :=
  ext1 (F := (A.st R H).flip {R.o}) (G := .id _) a fun s _ => by simp [A.st, hH.o, R.mo, levelPart_singleton]
theorem Lev.leading_step_eq_convolution (a b : Multiset R.E) : A.ld R H (A.st R H a b) = cv (A.ld R H a) (A.ld R H b) :=
  multiset_biadditive_ext (F := fun a b => A.ld R H (A.st R H a b)) (G := fun a b => cv (A.ld R H a) (A.ld R H b)) a b (by simp) (by simp) (fun a b c h1 h2 => by simp [h1, h2])
    (fun a b c h1 h2 => by simp [h1, h2]) fun s _ t _ => by
      simp only [A.st, multisetLift_singleton]
      rw [hH.ld (hH.m (le_s s) (le_s t)), R.Φm, firstSlice_convolution (hH s).1 (hH t).1]; simp [A.ld]
theorem Lev.ne (s : R.E) : A.ld R H {s} ≠ 0 := by
  obtain ⟨μ, hμ, e⟩ := (hH s).2
  intro h
  have : Fin.tail μ ∈ A.ld R H {s} := by
    simp only [A.ld, multisetLift_singleton]; exact (mem_addMonoidHom_multiset_iff _ _ _).2 ⟨μ, hμ, by simp [co_s, e]⟩
  simp [h] at this
end
theorem Lat.lx {n : ℕ} (L : Lat (n + 1)) {H : L.E → ℤ} (hH : Lev L.toRg H) : (∀ u ∈ L.x, H u ≤ 1) ∧ ∀ u ∈ L.y, H u ≤ 0 :=
  ⟨hH.iff.2 fun μ h => by have := (firstSlice_pw 1 one_ne_zero).2.2 μ (L.Φx ▸ h); omega, hH.iff.2 fun μ h => by have := (firstSlice_pw (-1) (by simp)).2.2 μ (L.Φy ▸ h); omega⟩
theorem step {n : ℕ} (L : Lat (n + 1)) : Nonempty (Step L) := by
  have hx (s : L.E) : ∃ h : ℤ, (∀ μ ∈ L.Φ {s}, μ 0 ≤ h) ∧ ∃ μ ∈ L.Φ {s}, μ 0 = h := by
    obtain ⟨μ, hμ, h⟩ := Multiset.exists_max_image (fun μ : Z (n + 1) => μ 0) (L.ne s)
    exact ⟨_, h, μ, hμ, rfl⟩
  choose H h1 h2 using hx
  have hH : Lev L.toRg H := fun s => ⟨h1 s, h2 s⟩
  have lx := (L.lx hH).1
  set T := st L.toRg H with hT
  have hl (v) : ld L.toRg H (T (pr H 1 L.x) v) = ld L.toRg H v := by rw [hH.leading_step_eq_convolution, hH.ld lx, L.Φx, (firstSlice_pw 1 one_ne_zero).2.1, zero_convolution₂]
  obtain ⟨F, π, σ, q1, q2, q3, q4, q5⟩ := quo (T (pr H 1 L.x)) H (ld L.toRg H) hH.ne hl fun s u hu => by
    rw [← pr_singleton_self (H := H) s, ← hH.st lx (le_s s), mem_levelPart] at hu; omega
  have cm (a b) : T a b = T b a := by rw [← hH.so b, hH.lc, hH.so, hH.so]
  let ρ := mapAddMonoidHom (σ 0)
  let m : Multiset F →+ Multiset F →+ Multiset F := ((T.comp ρ).compl₂ ρ).compr₂ π
  have su (k) (a : Multiset F) : π (a.map (σ k)) = a := ext1 (F := π.comp (mapAddMonoidHom (σ k))) (G := .id _) a fun e _ => q2 k e
  have u1 (a b) : π (T a (ρ (π b))) = π (T a b) := q5 _ (π.comp (T a)) (fun v => by simp only [AddMonoidHom.comp_apply]; rw [hH.lc, q1]) b
  have mπ (a b) : m (π a) (π b) = π (T a b) := by
    show π (T (ρ (π a)) (ρ (π b))) = _
    rw [u1, cm, u1, cm]
  let Φ := (ld L.toRg H).comp ρ
  have Φπ (v) : Φ (π v) = ld L.toRg H v := q5 _ _ hl v
  have ne (e : F) : Φ {e} ≠ 0 := hH.ne (σ 0 e)
  have lo : ld L.toRg H {L.o} = {0} := by simp only [ld, multisetLift_singleton, hH.o, L.Φo, co_s]; rfl
  obtain ⟨o, ho⟩ : ∃ o, π {L.o} = {o} := card_eq_one.1 (le_antisymm (by simpa [Φπ, lo] using card_le_h Φ ne (π {L.o}))
    (card_pos.2 fun h => by simpa [h, lo] using Φπ {L.o}))
  have G (a h) (ha : ∀ u ∈ a, H u ≤ h) (b : Multiset F) : ∀ᶠ k in atTop, pr H (k + h) (L.m a (b.map (σ k))) = (m (π (pr H h a)) b).map (σ (k + h)) := by
    obtain ⟨k0, h0⟩ := eventually_atTop.1 (ev_mem b fun e _ => q3 e)
    have lv (k) (hk : k0 ≤ k) : ∀ u ∈ b.map (σ k), H u = k := fun u hu => by
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hu; exact (h0 k hk e he).1
    have e (k) (hk : k0 ≤ k) : pr H (k + h) (L.m a (b.map (σ k))) = T (pr H h a) (b.map (σ k)) := by
      rw [add_comm k, hH.st ha fun u hu => (lv k hk u hu).le, levelPart_eq_self (lv k hk)]
    have i1 (j : ℕ) : T (pr H h a) (b.map (σ (k0 + j))) = it (T (pr H 1 L.x)) j (T (pr H h a) (b.map (σ k0))) := by
      induction j with
      | zero => simp [it]
      | succ j ih =>
        rw [it_succ_apply, ← ih, hH.lc]
        refine congrArg _ (ext1 (F := mapAddMonoidHom (σ _)) (G := (T (pr H 1 L.x)).comp (mapAddMonoidHom (σ _))) b fun e he => ?_)
        rw [Nat.cast_succ, ← add_assoc]; exact (h0 _ (by omega) e he).2.symm
    obtain ⟨j0, hj⟩ := eventually_atTop.1 (q4 (T (pr H h a) (b.map (σ k0))) (k0 + h) fun u hu => (mem_levelPart.1 (e k0 le_rfl ▸ hu)).2)
    filter_upwards [eventually_ge_atTop (k0 + j0)] with k hk
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = k0 + j := ⟨(k - k0).toNat, by omega⟩
    rw [e _ (by omega), i1, hj j (by omega), ← mπ, su, add_right_comm]
  have πm (a b h k) (ha : ∀ u ∈ a, H u ≤ h) (hb : ∀ u ∈ b, H u = k) : π (pr H (h + k) (L.m a b)) = m (π (pr H h a)) (π b) := by
    rw [hH.st ha fun u hu => (hb u hu).le, levelPart_eq_self hb, mπ]
  clear_value m Φ
  refine ⟨⟨H, ⟨F, m, o, Φ, fun a => ?_, fun a b c => ?_, fun a b => ?_, by rw [← ho, Φπ, lo], ne, fun s => ?_⟩, π, σ, hH, fun v k hv => (Φπ _).trans (hH.ld hv), q2,
    fun e => (q3 e).mono fun _ h => h.1, πm, G, ?_⟩⟩
  · rw [← su 0 a, ← ho, mπ, hH.so]
  · rw [← su 0 a, ← su 0 b, ← su 0 c, mπ, mπ, mπ, mπ, hH.lc]
  · rw [← su 0 a, ← su 0 b, mπ, Φπ, Φπ, Φπ, hH.leading_step_eq_convolution]
  · obtain ⟨C, hC⟩ := L.bd (σ 0 s)
    refine ⟨C, fun u v => ?_⟩
    obtain ⟨k, hk⟩ := (G {σ 0 s} _ (le_s _) {u}).exists
    rw [pr_singleton_self, q2] at hk
    rw [← count_map_eq_count' (σ _) _ (fun e e' h => singleton_inj.1 (by rw [← q2, h, q2])), ← hk]
    exact (count_le_of_le _ levelPart_le).trans (hC _ _)
  · rw [← hH.so (pr H 1 L.x), q1]; exact ho
end UnramifiedPlaces.BasedRingRigidity.A
