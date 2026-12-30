import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Dihedral

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open DihedralGroup Dihedral
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)

namespace Dihedral

theorem exists_flow {F : Type} [Group F] {k : ℕ} (G : CuspidalGraphOfGroups F k 0) (hk : 0 < k)
    (hG : ∀ v, 3 ≤ 2 * G.gv v + G.nv v) :
    ∃ w : GraphFlag k 0 → ℤ, (∃ b, w b ≠ 0) ∧ (∀ e, w (.inl (e, false)) = -w (.inl (e, true))) ∧
      ∀ v, G.gv v = 0 → ∑ j, w (G.ev v j).1 = 0 := by
  have hsum : ∑ v, G.nv v = k * 2 := by
    simpa using Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))
  have hcard : Fintype.card {v // G.gv v = 0} * 3 ≤ ∑ v, G.nv v := by
    rw [Fintype.card_subtype, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hG v
    split_ifs <;> omega
  let flow : GraphFlag k 0 → (Fin k → ℤ) →ₗ[ℤ] ℤ :=
    Sum.elim (fun b => cond b.2 (LinearMap.proj b.1) (-LinearMap.proj b.1)) Fin.elim0
  let div : (Fin k → ℤ) →ₗ[ℤ] {v // G.gv v = 0} → ℤ :=
    LinearMap.pi fun v => ∑ j, flow (G.ev v.1 j).1
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ LinearMap.ker div, c ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
      have := card_le_of_injective ℤ div (LinearMap.ker_eq_bot.1 h)
      rw [Fintype.card_fin] at this
      omega
  obtain ⟨e, he⟩ := Function.ne_iff.1 hne
  exact ⟨fun b => flow b c, ⟨.inl (e, true), he⟩, fun _ => rfl,
    fun v hv => (LinearMap.sum_apply _ _ _).symm.trans (congrFun (LinearMap.mem_ker.1 hc) ⟨v, hv⟩)⟩

theorem exists_rel_eq_one (N : ℕ) {g l : ℕ} (w : Fin l → ℤ) (hw : g = 0 → ∑ j, w j = 0) :
    ∃ a b : Fin g → DihedralGroup N, rel a b (fun j => r (2 * w j : ℤ)) = 1 := by
  simp only [rel, prod_ofFn_r, ← Int.cast_sum, ← Finset.mul_sum]
  generalize ∑ j, w j = s at hw
  cases g with
  | zero => exact ⟨1, 1, by simp [hw rfl]⟩
  | succ g =>
    refine ⟨Fin.cons (r (-s)) 1, Fin.cons (sr 0) 1, ?_⟩
    simp [List.ofFn_succ, two_mul]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem exists_zpow_of_mem_cyc {P : Type} [Group P] {ψ : F →* P} (hψ : IsLocallyConstant ψ) {l : ℕ}
    {y z : Fin l → F} (h : Cyc y = Cyc z) : ∃ i : ℤ, ∀ j, ψ (z j) ^ i = ψ (y j) := by
  have hy : y ∈ Cyc z := h ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
  have hnear : ∀ᶠ x in nhds y, ∀ j, ψ (x j) = ψ (y j) := Filter.eventually_all.2 fun j =>
    (hψ.comp_continuous (continuous_apply j)).eventually_eq y
  obtain ⟨_, hx, i, rfl⟩ := mem_closure_iff_nhds.1 hy _ hnear
  exact ⟨i, fun j => (map_zpow ψ _ _).symm.trans (hx j)⟩

variable (p : ℕ) [Fact p.Prime]

theorem exists_vertex_hom {g l : ℕ} {α β : Fin g → F} {y z : Fin l → F}
    (hF : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll α β z) (hy : Cyc y = Cyc z) (w : Fin l → ℤ) (hw : g = 0 → ∑ j, w j = 0) :
    ∃ φ : ∀ n : ℕ, F →* DihedralGroup (p ^ n), (∀ n, IsLocallyConstant (φ n)) ∧
      (∀ (m n : ℕ) (h : m ≤ n) (x : F), reduce (pow_dvd_pow p h) (φ n x) = φ m x) ∧
      ∀ n j, φ n (y j) = r (2 * w j : ℤ) := by
  obtain ⟨a, b, hab⟩ := exists_rel_eq_one 0 w hw
  have hex (n : ℕ) := hF.2 (DihedralGroup (p ^ n)) (fun i => reduce (dvd_zero _) (a i))
    (fun i => reduce (dvd_zero _) (b i)) (fun j => r (2 * w j : ℤ)) <| by
      simpa only [rel, map_mul, map_inv, map_one, map_list_prod, List.map_ofFn, Function.comp_def,
        reduce_r, map_intCast] using congrArg (reduce (dvd_zero (p ^ n))) hab
  choose ψ hψ huniq using hex
  choose hloc hα hβ hz using hψ
  have hred (m n : ℕ) (h : m ≤ n) (x : F) : reduce (pow_dvd_pow p h) (ψ n x) = ψ m x := by
    refine DFunLike.congr_fun (huniq m ((reduce (pow_dvd_pow p h)).comp (ψ n))
      ⟨(hloc n).comp (reduce _), ?_⟩) x
    simp only [MonoidHom.comp_apply, hα, hβ, hz, reduce_reduce, reduce_r, map_intCast, implies_true,
      and_self]
  obtain ⟨u, hu⟩ := exists_padicInt_forall (fun n u => ∀ j, scale u (ψ n (y j)) = ψ n (z j))
    (fun n => by
      obtain ⟨i, hi⟩ := exists_zpow_of_mem_cyc (hloc n) hy.symm
      obtain ⟨i', hi'⟩ := exists_zpow_of_mem_cyc (hloc n) hy
      exact ⟨i, fun j => by rw [← hi j, ← hi' j, hz, r_zpow, r_zpow, scale_r]⟩)
    fun n u h j => by
      rw [← hred n (n + 1) n.le_succ, ← reduce_scale n.le_succ, h, hred n (n + 1) n.le_succ]
  refine ⟨fun n => (scale (PadicInt.toZModPow n u)).comp (ψ n), fun n => (hloc n).comp (scale _),
    fun m n h x => ?_, fun n j => (hu n j).trans (hz n j)⟩
  simp only [MonoidHom.comp_apply, reduce_scale h, hred m n h]

omit [IsTopologicalGroup F] in
theorem exists_graph_hom {k l : ℕ} {G : CuspidalGraphOfGroups F k l} (hG : AbsoluteGrothendieck.ProfiniteNodalTheorem.PresAll G)
    (φ : ∀ v (n : ℕ), G.D v →* DihedralGroup (p ^ n)) (hφ : ∀ v n, IsLocallyConstant (φ v n))
    (hred : ∀ v (m n : ℕ) (h : m ≤ n) x, reduce (pow_dvd_pow p h) (φ v n x) = φ v m x)
    (hedge : ∀ n, G.Cmp (φ · n) 1) (v : Fin (G.r + 1)) :
    ∃ f : ∀ n : ℕ, F →* DihedralGroup (p ^ n), (∀ n, IsLocallyConstant (f n)) ∧
      (∀ (m n : ℕ) (h : m ≤ n) (x : F), reduce (pow_dvd_pow p h) (f n x) = f m x) ∧
      ∀ n (d : G.D v), f n d = φ v n d := by
  choose a ha huniq using fun n => hG (DihedralGroup (p ^ n)) (φ · n) 1 (hφ · n) (hedge n)
  choose hloc hbase hD ht using ha
  refine ⟨fun n => (MulAut.conj ((a n).2 v)⁻¹).toMonoidHom.comp (a n).1,
    fun n => (hloc n).comp (MulAut.conj _), fun m n h x => ?_, fun n d => by simp [hD, mul_assoc]⟩
  have := huniq m ((reduce (pow_dvd_pow p h)).comp (a n).1, reduce (pow_dvd_pow p h) ∘ (a n).2)
    ⟨(hloc n).comp (reduce _), by simp [hbase], fun v d => by simp [hD, hred v m n h],
      fun e => by simp [ht]⟩
  simp [← this]

end Dihedral

theorem vanishingCycle : VanishingCycle := by
  intro F _ _ _ _ _ _ k G p _ hk hstr hpres
  obtain ⟨w, ⟨b, hb⟩, hflip, hw⟩ := exists_flow G hk fun v => (hstr.1 v).2.1
  choose φ hφ hred hy using fun v =>
    exists_vertex_hom p (hstr.1 v).2.2.1 (hstr.1 v).2.2.2 (fun j => w (G.ev v j).1) (hw v)
  have hflag (n : ℕ) (b : GraphFlag k 0) : φ _ n (G.yD b) = r (2 * w b : ℤ) := by
    simpa only [AbsoluteGrothendieck.ProfiniteNodalTheorem.yG, CuspidalGraphOfGroups.yD, Equiv.apply_symm_apply] using
      hy (G.vx b) n ((G.ev _).symm ⟨b, rfl⟩)
  obtain ⟨f, hf, hfred, hfφ⟩ :=
    exists_graph_hom p hpres φ hφ hred (fun n e => by simp [hflag, hflip]) (G.vx b)
  obtain ⟨U, hU, χ, hopen, hindex, hχ, hadd, hval⟩ :=
    exists_character f hf hfred (G.y b) (2 * w b) fun n => (hfφ n (G.yD b)).trans (hflag n b)
  exact ⟨b, U, hU, χ, hopen, hindex, hχ, hadd, by simpa [hval] using hb⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
