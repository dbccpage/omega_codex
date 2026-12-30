import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {v : F.Prime}
namespace DeepPrimeGenerators
variable (p) in
def pows (Γ : Type) [CommGroup Γ] : Subgroup Γ := (powMonoidHom p : Γ →* Γ).range
theorem isOpen_pows (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] : IsOpen (pows p Γ : Set Γ) := by
  simpa only [pow_one, pows] using IsFiniteZpModule.isOpen_range_pow (G := Γ) 1

theorem lower_toCl (l : S ≤ T) (g) : Fld.Lev.lower l (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (by simp))
theorem deep_prime {w : Place p} : Deep (F.prime w) ↔ w.IsDeep F.G := by
  rw [Deep, ← F.mover_smul]
  exact ⟨fun h => by simpa using h.smul (inv_mem (F.mover_mem w)), (·.smul (F.mover_mem w))⟩
theorem deep_new (hT : T.IsDeep) (a : v ∈ T.primes) (c : v ∉ S.primes) : Deep v := (hT _ (T.mem_primes.1 a)).resolve_left fun w => c (Wild.mem w S)

theorem forall_dec (P : S.LevelClassGroup → Prop) (w : Place p) : (∀ g : F.G, ↑g ∈ w.D → P (S.toCl g)) ↔ ∀ g ∈ Dec (F.prime w), P (S.toCl g) :=
  (MulAut.conj (⟨_, F.mover_mem w⟩ : F.G)).toEquiv.forall_congr fun g => imp_congr
    (by rw [Dec, Subgroup.mem_subgroupOf, ← F.mover_smul, Place.mem_D_smul]; simp [mul_assoc]) (by simp)
theorem van_iff {η} (h : η ∈ S.homs (ZMod p)) {w : Place p} : BaseChange₃.Van η w ↔ ∀ g ∈ Dec (F.prime w), η g = 0 := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  simp only [BaseChange₃.Van, e]; exact forall_dec (fun c => (f c).toAdd = 0) w
theorem homs_down {η} (h : η ∈ T.homs (ZMod p)) (H : ∀ v ∈ T.primes, v ∉ S.primes → ∀ g ∈ Dec v, η g = 0) : η ∈ S.homs (ZMod p) :=
  let ⟨a, c, u⟩ := T.mem_homs_zmod.1 h
  S.mem_homs_zmod.2 ⟨a, c, fun w s g i => (em (w ∈ T)).elim
    (fun t => (van_iff h).2 (H _ (T.prime_mem_primes.2 t) (mt S.prime_mem_primes.1 s)) g (w.I_le_D i)) (u w · g i)⟩

theorem gamma_le {K : Subgroup S.LevelClassGroup} (cl : IsClosed (K : Set S.LevelClassGroup))
    (h : ∀ g, F.ε g = 1 → ∃ k, F.ε k = 1 ∧ S.toCl k ∈ K ∧ S.toCl g / S.toCl k ∈ pows p S.LevelClassGroup) {g} (e : F.ε g = 1) : S.toCl g ∈ K := by
  obtain ⟨c, m, -, -, z, -⟩ := F.exists_cyc
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 (m S)
  simp only [hf] at z
  have A (n : ℕ) : ∃ x, F.ε x = 1 ∧ S.toCl g / S.toCl x ^ p ^ n ∈ K := by
    induction n with
    | zero => exact ⟨g, e, by simp⟩
    | succ n ih =>
      obtain ⟨x, ex, m⟩ := ih
      obtain ⟨k, ek, mk, y, hy⟩ := h x ex
      obtain ⟨y, rfl⟩ := toCl_surjective _ _ y
      have hy : S.toCl y ^ p = _ := hy
      refine ⟨y, (z y).1 ((smul_eq_zero.1 ?_).resolve_left (NeZero.ne p)), ?_⟩
      · rw [← toAdd_pow, ← map_pow, hy, map_div, toAdd_div, (z x).2 ex, (z k).2 ek, sub_self]
      · rw [pow_succ', pow_mul, hy, div_pow, ← div_mul]; exact mul_mem m (pow_mem mk _)
  by_contra c
  obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup ((cl.isOpen_compl.preimage (continuous_div_left' (S.toCl g))).mem_nhds (x := 1) (by simpa))
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem U
  obtain ⟨x, -, m⟩ := A n
  exact hU (hn _) m

theorem gamma_of_l1 (h1 : S.L1) {K : Subgroup S.LevelClassGroup} (cl : IsClosed (K : Set S.LevelClassGroup)) (h : ∀ v ∈ S.primes, Deep v → ∀ g ∈ Dec v, S.toCl g ∈ K)
    {g} (e : F.ε g = 1) : S.toCl g ∈ K := by
  refine gamma_le cl (fun g e => ?_) e
  obtain ⟨N, hN⟩ : ∃ N, N = F.ε.ker.map S.toCl.toMonoidHom ⊓ K ⊔ pows p S.LevelClassGroup := ⟨_, rfl⟩
  suffices S.toCl g ∈ N by
    obtain ⟨_, ⟨⟨k, a, rfl⟩, c⟩, y, m, e⟩ := Subgroup.mem_sup.1 (hN.le this)
    exact ⟨k, a, c, eq_div_of_mul_eq'' e ▸ m⟩
  obtain ⟨_⟩ : Nonempty (Module (ZMod p) (Additive (S.LevelClassGroup ⧸ N))) := .intro <| AddCommGroup.zmodModule fun x => QuotientGroup.induction_on x fun y =>
    (QuotientGroup.eq_one_iff (y ^ p)).2 (hN.ge (Subgroup.mem_sup_right ⟨y, rfl⟩))
  refine (QuotientGroup.eq_one_iff _).1 ((forall_dual_apply_eq_zero_iff (ZMod p) (Additive.ofMul (S.toCl g : S.LevelClassGroup ⧸ N))).1 fun f => ?_)
  have m : (fun g => f (.ofMul (S.toCl g))) ∈ S.homs (ZMod p) :=
    S.mem_homs_iff.2 ⟨f.toAddMonoidHom.toMultiplicativeRight.comp (QuotientGroup.mk' N), fun _ => rfl⟩
  obtain ⟨c, hc⟩ := h1 _ m fun w s d => (van_iff m).2 fun g a => by
    have d := deep_prime.2 d
    rw [(QuotientGroup.eq_one_iff (S.toCl g)).2 (hN.ge (Subgroup.mem_sup_left ⟨⟨g, d.2 ⟨a, g.2⟩, rfl⟩, h _ (S.prime_mem_primes.2 s) d g a⟩))]
    exact f.map_zero
  obtain ⟨_, -, -, s, z, -⟩ := F.exists_cyc
  simpa [← s, (z g).2 e] using congrFun hc g

variable (S) in
theorem isTest_coset {g} (e : F.ε g = 1) : IsTest S {k | S.toCl g / S.toCl k ∈ pows p S.LevelClassGroup} :=
  ⟨(isOpen_pows S.LevelClassGroup).preimage (continuous_const.div' S.toCl.continuous), fun _ a _ => by simpa using a,
    fun _ a k ⟨_, w, i⟩ => by simpa [show S.toCl k = 1 from toCl_inertia w i] using a, g, by simp, e⟩

variable (S) in
theorem eventually_coset : ∀ᶠ T in big F, ∀ g, F.ε g = 1 → ∃ w ∈ T.primes, Fresh w S ∧ S.toCl g / S.toCl (frob w) ∈ pows p S.LevelClassGroup := by
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_pows S.LevelClassGroup)
  have := (Set.toFinite ((fun g => (S.toCl g : S.LevelClassGroup ⧸ pows p S.LevelClassGroup)) '' {g | F.ε g = 1})).eventually_all (l := big F)
    (p := fun c T => ∃ w ∈ T.primes, Fresh w S ∧ c = S.toCl (frob w))
  simp only [Set.forall_mem_image, QuotientGroup.eq_iff_div_mem] at this
  exact this.2 fun g e => (isTest_coset S e).eventually

theorem ker_le (l : S ≤ T) {K : Subgroup T.LevelClassGroup} (c : IsClosed (K : Set T.LevelClassGroup)) (h : ∀ w ∈ T, w ∉ S → ∀ g : F.G, ↑g ∈ w.I → T.toCl g ∈ K) :
    (Fld.Lev.lower l).toMonoidHom.ker ≤ K := by
  refine (Cl.ker_map F.K l).le.trans (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le K).2 ?_) c)
  rintro _ ⟨w, a, x, hx, rfl⟩
  rw [cl_of_mem hx.2]; exact h w a.1 a.2 _ hx.1
end DeepPrimeGenerators

end ArtinAllFields.Gal
