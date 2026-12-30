import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.AvatarKernels
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8c_lim
open DworkFamily.St (Ql AbsGaloisRat)

variable {p : ℕ} [hp : Fact p.Prime]

theorem ofSeq_mem_iff {G : Subgroup AbsGaloisRat} (hG : IsOpen (G : Set AbsGaloisRat)) {GK : Subgroup (ArtinSoluble.𝔾 p)}
    (hGK : ∀ g, g ∈ GK ↔ ArtinSoluble.toAbsoluteGalois p g ∈ G) (s : ℕ → AbsGaloisRat) : ArtinSoluble.ofSeq p s ∈ GK ↔ ∀ᶠ m in ArtinSoluble.NatHyperfilter, s m ∈ G := by
  rw [hGK, ArtinSoluble.toAbsGaloisRat_ofSeq]
  exact ⟨fun h => ArtinSoluble.tendsto_ultralimit s (hG.mem_nhds h),
    (Subgroup.isClosed_of_isOpen G hG).mem_of_tendsto (ArtinSoluble.tendsto_ultralimit s)⟩

section lim
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : ℕ → AbsGaloisRat → Ql p} (hM : 0 < M)

def fr (n : ℕ) (a : AbsGaloisRat) : rootsOfUnity M (Ql p) :=
  if h : Good G N M b (c n) ∧ a ∈ G then h.1.hom hM ⟨a, h.2⟩ else 1

theorem fr_val {n : ℕ} (h : Good G N M b (c n)) {a : AbsGaloisRat} (ha : a ∈ G) :
    (((fr (G := G) (N := N) (b := b) (c := c) hM n a : rootsOfUnity M (Ql p)) : (Ql p)ˣ) : Ql p) = c n a := by
  unfold fr; rw [dif_pos ⟨h, ha⟩]; rfl

end lim


section lim2
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : ℕ → AbsGaloisRat → Ql p} (hM : 0 < M)
  (hG : IsOpen (G : Set AbsGaloisRat)) (hN : N.Normal) (hNo : IsOpen (N : Set AbsGaloisRat)) (hNG : N ≤ G)

include hM in
theorem disc : DiscreteTopology (rootsOfUnity M (Ql p)) := by
  have : NeZero M := ⟨hM.ne'⟩
  infer_instance

theorem fr_kernel :
    ∀ n, Good G N M b (c n) → ∀ a b', a⁻¹ * b' ∈ (kernelGaloisSeq G N M b c hM hG hN hNo hNG).U n →
      fr (G := G) (N := N) (b := b) (c := c) hM n a = fr (G := G) (N := N) (b := b) (c := c) hM n b' := by
  intro n h a b' hab
  obtain ⟨h1, h2⟩ := mem_kernelCoreSeq h hab
  by_cases ha : a ∈ G
  · have hb : b' ∈ G := by simpa using G.mul_mem ha h1
    ext
    rw [fr_val hM h ha, fr_val hM h hb]
    have := h.mul _ ha _ h1
    rwa [mul_inv_cancel_left, h2, mul_one, eq_comm] at this
  · have hb : b' ∉ G := fun hb => ha (by simpa using G.mul_mem hb (G.inv_mem h1))
    unfold fr; rw [dif_neg (fun h' => ha h'.2), dif_neg (fun h' => hb h'.2)]

end lim2


section lim3
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : ℕ → AbsGaloisRat → Ql p} (hM : 0 < M)
  (hG : IsOpen (G : Set AbsGaloisRat)) (hN : N.Normal) (hNo : IsOpen (N : Set AbsGaloisRat)) (hNG : N ≤ G)
  (hE : ∀ᶠ n in ArtinSoluble.NatHyperfilter, Good G N M b (c n))

def AvatarLimitFunction : ArtinSoluble.𝔾 p → rootsOfUnity M (Ql p) := ArtinSoluble.limFun p (fr (G := G) (N := N) (b := b) (c := c) hM)

include hG hN hNo hNG hE in
theorem continuous_Lf_spec : Continuous (AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM) ∧
    ∀ s, AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM (ArtinSoluble.ofSeq p s) =
      ArtinSoluble.ulim fun m => fr (G := G) (N := N) (b := b) (c := c) hM m (s m) := by
  have := disc (p := p) hM
  have : NeZero M := ⟨hM.ne'⟩
  exact ArtinSoluble.limFun_spec (p := p) (fr hM) (fun (_ : Unit) => id) (fun _ => IsLocallyConstant.of_discrete _)
    (fun x y h => h ()) (fun _ => ⟨kernelGaloisSeq G N M b c hM hG hN hNo hNG,
      hE.mono fun n hn a b' h => fr_kernel hM hG hN hNo hNG n hn a b' h⟩)

theorem fr_one {n : ℕ} : fr (G := G) (N := N) (b := b) (c := c) hM n 1 = 1 := by
  by_cases h : Good G N M b (c n)
  · ext; rw [fr_val hM h G.one_mem, h.map_one hM]; rfl
  · unfold fr; rw [dif_neg (fun h' => h h'.1)]

end lim3

end ArtinGaloisProofs.F8c_lim
