import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.CochainDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.FarrellTheorem.Higman
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.FarrellTheorem.HomologyToCohomology
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.FarrellTheorem.EquivariantMean
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Far
open ArtinSoluble.Z.K
variable {p : ℕ} [Fact p.Prime] {R Γ B I L : Type} [CommRing R] [Group Γ] [AddCommGroup B] [Module R B] [MulAction Γ I] {ρ : Representation R Γ B}

def subRep {S : AddSubgroup B} (h : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) : Representation ℤ Γ S where
  toFun γ := (AddMonoidHom.mk' (fun x : S => (⟨ρ γ x, h γ _ x.2⟩ : S)) (by simp)).toIntLinearMap
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem subRep_apply {S : AddSubgroup B} (h : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) (γ x) : (subRep h γ x).1 = ρ γ x := rfl

theorem van_of_norms [Countable Γ] {b} (dim : Ch.HasHomologicalDimensionLE Γ b) (char : ∀ x : B, p • x = 0) {Z : AddSubgroup B} (st : ∀ γ, ∀ b ∈ Z, ρ γ b ∈ Z)
    (h : ∀ (P : Type) [Group P] [Fintype P] (ι : P →* Γ), Function.Injective ι → IsPGroup p P → ∀ x ∈ Z, (∀ g, ρ (ι g) x = x) →
      ∃ y ∈ Z, ∑ g, ρ (ι g) y = x) : Van ρ Z (b + 1) := by
  intro z h1 h2 h3
  have ch (x : Z) : p • x = 0 := Subtype.ext (char _)
  have hig (F : Subgroup Γ) [Fintype F] : ∃ φ : Z →+ Z, ∀ x, ∑ g : F, subRep st g (φ (subRep st g.1⁻¹ x)) = x := by
    have P : Sylow p F := default
    refine higman_of_index ((subRep st).comp F.subtype) ch P.1 P.not_dvd_index
      (higman ((subRep st).comp (F.subtype.comp P.1.subtype)) P.2 ch fun x hx => ?_)
    obtain ⟨y, y1, y2⟩ := h P.1 (F.subtype.comp P.1.subtype) (Subtype.val_injective.comp Subtype.val_injective) P.2 x x.2
      fun g => congrArg Subtype.val (hx g)
    exact ⟨⟨y, y1⟩, Subtype.ext (by simpa using y2)⟩
  obtain ⟨c, hc⟩ : ∃ c : List Γ → Z, ∀ s, (c s).1 = if s.length = b + 3 then z s else 0 :=
    ⟨fun s => ⟨if s.length = b + 3 then z s else 0, by split_ifs with l; exacts [h2 s l, zero_mem _]⟩, fun _ => rfl⟩
  obtain ⟨w, w1, w2⟩ := exact_of_hDim dim hig le_rfl (c := c)
    (fun γ s => Subtype.ext (by rw [subRep_apply, hc, hc, h1, List.length_map]; split_ifs <;> simp))
    fun s l => Subtype.ext ((map_cob Z.subtype _ _).trans ((cob_congr fun t _ _ => (hc t).trans (if_pos (by omega))).trans (h3 s l)))
  exact ⟨fun s => Z.subtype (w s), fun γ s => congrArg Subtype.val (w1 γ s), fun s => (w s).2, fun s l => by
    rw [← map_cob, w2 s l]; exact (hc s).trans (if_pos l)⟩

variable (ρ) in
def InvEx (D : B →+ B) (S N : ℕ → AddSubgroup B) (H : Subgroup Γ) (n : ℕ) : Prop :=
  ∀ c ∈ S (n + 1), D c ∈ N (n + 2) → (∀ γ ∈ H, ρ γ c = c) → ∃ e ∈ S n, c - D e ∈ N (n + 1) ∧ ∀ γ ∈ H, ρ γ e = e

theorem invEx_top [Countable Γ] {b m} (dim : Ch.HasHomologicalDimensionLE Γ b) (char : ∀ x : B, p • x = 0) {D : B →+ B} {S N : ℕ → AddSubgroup B}
    (hD : ∀ γ b, D (ρ γ b) = ρ γ (D b)) (DD : ∀ x, D (D x) = 0) (hS : ∀ n, Mean ρ (S n)) (hN : ∀ n, Mean ρ (N n)) (le : ∀ n, N n ≤ S n)
    (dS : ∀ n, ∀ x ∈ S n, D x ∈ S (n + 1)) (dN : ∀ n, ∀ x ∈ N n, D x ∈ N (n + 1))
    (fin : ∀ H : Subgroup Γ, Finite H → IsPGroup p H → ∀ n ≥ m, InvEx ρ D S N H n) : InvEx ρ D S N ⊤ (m + b + 2) := by
  let Z (n) := S n ⊓ (N (n + 1)).comap D
  have mz {n x} : x ∈ Z n ↔ x ∈ S n ∧ D x ∈ N (n + 1) := Iff.rfl
  have mem (n) (hn : m ≤ n) (x) : x ∈ Z (n + 1) ↔ ∃ a ∈ S n, x - D a ∈ N (n + 1) :=
    ⟨fun h => (fin ⊥ inferInstance .of_bot n hn x h.1 h.2 (by simp)).imp fun _ h => ⟨h.1, h.2.1⟩,
      fun ⟨a, h, k⟩ => mz.2 ⟨by simpa using add_mem (le _ k) (dS _ _ h), by simpa [DD] using dN _ _ k⟩⟩
  have base : Van ρ (Z (m + 1)) (b + 1) := by
    refine van_of_norms dim char (fun γ x h => mz.2 ⟨(hS _).smul γ _ h.1, hD γ x ▸ (hN _).smul γ _ h.2⟩) fun P _ _ ι inj pg x hx fix => ?_
    obtain ⟨e, e1, e2, e3⟩ := fin ι.range (.of_surjective _ ι.rangeRestrict_surjective) (pg.of_surjective _ ι.rangeRestrict_surjective) m le_rfl x
      hx.1 hx.2 (by simpa using fix)
    obtain ⟨y, y1, y2⟩ := (hS _).norm ι inj e1 (by simpa using e3)
    obtain ⟨v, v1, v2⟩ := (hN _).norm ι inj e2 fun g => by rw [map_sub, fix, ← hD, e3 _ ⟨g, rfl⟩]
    refine ⟨D y + v, (mem _ le_rfl _).2 ⟨y, y1, by simpa⟩, ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ← hD, ← map_sum, y2, v2, add_sub_cancel]
  have sh (n) (hn : m + 1 ≤ n) : ∀ r, n + r = m + b + 2 → Van ρ (Z n) r := by
    induction n, hn using Nat.le_induction with
    | base => intro r e; rwa [show r = b + 1 by omega]
    | succ n hn ih => exact fun r e => (ih (r + 1) (by omega)).shift hD (hS _) (hN _) (mem _ (by omega))
  intro c c1 c2 c3
  obtain ⟨e, e1, e2⟩ := (mem (m + b + 2) (by omega) c).1 ⟨c1, c2⟩
  obtain ⟨z, z1, z2⟩ := (sh (m + b + 2) (by omega) 0 rfl).exists_invariant (c := e) fun γ =>
    mz.2 ⟨sub_mem ((hS _).smul γ _ e1) e1, by simpa [hD, c3] using sub_mem e2 ((hN _).smul γ _ e2)⟩
  exact ⟨e - z, sub_mem e1 z1.1, by rw [map_sub, ← sub_add]; exact add_mem e2 z1.2, fun γ _ => z2 γ⟩

variable [AddCommGroup L] [DistribMulAction Γ L] {S N : List I → AddSubgroup L} {n : ℕ} {c : List I → L} {H : Subgroup Γ}

def co (S : List I → AddSubgroup L) (n : ℕ) : AddSubgroup (List I → L) := .pi .univ fun s => if s.length = n + 1 then S s else ⊥

theorem mem_co : c ∈ co S n ↔ (∀ s, s.length = n + 1 → c s ∈ S s) ∧ ∀ s, s.length ≠ n + 1 → c s = 0 := by
  rw [co, AddSubgroup.mem_pi, ← forall_and]; exact forall_congr' fun s => by split_ifs with l <;> simp [l]

theorem cob_off (h : c ∈ co S n) (s : List I) (l : s.length ≠ n + 2) : cob c s = 0 :=
  (cob_congr fun t _ _ => (mem_co.1 h).2 t (by omega)).trans cob_zero

theorem cob_co (hS : IsFreeSheaf Γ S) (n c) (h : c ∈ co S n) : cobHom c ∈ co S (n + 1) :=
  mem_co.2 ⟨fun s l => cob_mem fun t ht _ => hS.mono (List.ne_nil_of_length_pos (by omega)) ht ((mem_co.1 h).1 t (by omega)), cob_off h⟩

theorem mean_co (char : ∀ x : L, p • x = 0) (stab : ∀ i : I, Nat.card (MulAction.stabilizer Γ i) ∣ p) (hS : IsFreeSheaf Γ S) (n) :
    Mean (cochainRep (.ofDistribMulAction ℤ Γ L) I) (co S n) := by
  refine mean_pi (fun γ s x => ?_) fun s => ?_
  · rw [List.length_map]; split_ifs with l
    exacts [hS.smul γ s (List.ne_nil_of_length_pos (by omega)) x, by simp +contextual]
  split_ifs with l; swap
  · exact ⟨0, by simp⟩
  have ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hp : p.Prime := Fact.out
  obtain ⟨K, hK⟩ : ∃ K : Subgroup Γ, ∀ γ, γ ∈ K ↔ ∀ i ∈ s, γ • i = i := ⟨⨅ i ∈ s, MulAction.stabilizer Γ i, by simp [Subgroup.mem_iInf]⟩
  have hK' (γ : Γ) : s.map (γ • ·) = s ↔ γ ∈ K := by rw [hK, ← List.map_inj_left, List.map_id']
  have dv : Nat.card K ∣ p := (Subgroup.card_dvd_of_le fun γ h => (hK γ).1 h _ (List.head_mem ne)).trans (stab (s.head ne))
  have : Finite K := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero hp.ne_zero dv)
  have := Fintype.ofFinite K
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp (m := 1) (i := Nat.card K)).1 (by rwa [pow_one])
  have ch (x : S s) : p • x = 0 := Subtype.ext (char _)
  obtain ⟨τ, hτ⟩ : ∃ τ : Representation ℤ K (S s), ∀ g x, (τ g x).1 = g.1 • x.1 :=
    ⟨subRep (ρ := (Representation.ofDistribMulAction ℤ Γ L).comp K.subtype) fun g x hx => by
      have := hS.smul g.1 s ne x hx; rwa [(hK' _).2 g.2] at this, fun _ _ => rfl⟩
  obtain ⟨φ, hφ⟩ := higman τ (.of_card hk) ch fun x hx => by
    obtain ⟨y, y1, y2⟩ := hS.free s ne K (fun γ => (hK γ).1) x x.2 fun γ h => by rw [← hτ ⟨γ, h⟩, hx]
    exact ⟨⟨y, y1⟩, Subtype.ext (by simpa [hτ, finsum_eq_sum_of_fintype] using y2)⟩
  obtain ⟨π, hπ⟩ := ArtinSoluble.R.Higman.gen_inv ch char (S s).subtype
  refine ⟨.mk' (fun f => ∑ g : K, (τ g (φ (π ((g⁻¹).1 • f g)))).1) (by simp [Finset.sum_add_distrib]), fun f => sum_mem fun _ _ => Subtype.property _,
    fun x hx => ?_, fun γ hγ f => ?_⟩
  · have e (g : K) : π (g.1 • x) = τ g ⟨x, hx⟩ := by rw [← hτ g ⟨x, hx⟩]; exact Subtype.ext (hπ _)
    simp only [AddMonoidHom.mk'_apply, e]; simpa using congrArg Subtype.val (hφ ⟨x, hx⟩)
  · simp only [AddMonoidHom.mk'_apply]
    rw [← Equiv.sum_comp (Equiv.mulLeft (⟨γ, (hK' γ).1 hγ⟩ : K))]
    simp [hτ, mul_smul, Finset.smul_sum]

theorem ex_iff : EquivariantCochainsExactAt H S N n ↔ InvEx (cochainRep (.ofDistribMulAction ℤ Γ L) I) cobHom (co S) (co N) H n := by
  have up {n c} (h : c ∈ co S n) (k : ∀ γ ∈ H, cochainRep (.ofDistribMulAction ℤ Γ L) I γ c = c) : IsCochain H S c := by
    refine ⟨fun s _ => ?_, fun γ hγ s _ => ?_⟩
    · by_cases l : s.length = n + 1
      exacts [(mem_co.1 h).1 s l, (mem_co.1 h).2 s l ▸ zero_mem _]
    · simpa [cochainRep_apply, Function.comp_def] using (congrFun (k γ hγ) (s.map (γ • ·))).symm
  have down (n) {c} (h : IsCochain H S c) : ∃ c' ∈ co S n, (∀ γ ∈ H, cochainRep (.ofDistribMulAction ℤ Γ L) I γ c' = c') ∧
      ∀ s, s.length = n + 1 → c' s = c s := by
    refine ⟨fun s => if s.length = n + 1 then c s else 0, mem_co.2 ⟨fun s l => ?_, fun s l => if_neg l⟩, fun γ hγ => funext fun s => ?_, fun s l => if_pos l⟩
    · simpa [l] using h.mem s (List.ne_nil_of_length_pos (by omega))
    · by_cases l : s.length = n + 1
      · simp [cochainRep_apply, l, h.eqv _ (inv_mem hγ) s (List.ne_nil_of_length_pos (by omega))]
      · simp [cochainRep_apply, l]
  constructor
  · intro h c c1 c2 c3
    obtain ⟨e, e1, e2⟩ := h c (up c1 c3) (mem_co.1 c2).1
    obtain ⟨f, f1, f2, f3⟩ := down n e1
    refine ⟨f, f1, mem_co.2 ⟨fun s l => ?_, fun s l => by simp [(mem_co.1 c1).2 s l, cob_off f1 s l]⟩, f2⟩
    rw [Pi.sub_apply, cobHom_apply, cob_congr fun t _ _ => f3 t (by omega)]; exact e2 s l
  · intro h c c1 c2
    obtain ⟨f, f1, f2, f3⟩ := down (n + 1) c1
    obtain ⟨e, e1, e2, e3⟩ := h f f1 (mem_co.2 ⟨fun s l => by rw [cobHom_apply, cob_congr fun t _ _ => f3 t (by omega)]; exact c2 s l, cob_off f1⟩) f2
    exact ⟨e, up e1 e3, fun s l => f3 s l ▸ (mem_co.1 e2).1 s l⟩

end ArtinAllFields.SphereSpectrum.SmithTheory.Far
