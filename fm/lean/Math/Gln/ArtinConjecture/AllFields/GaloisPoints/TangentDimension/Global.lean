import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.Wild
import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
noncomputable section
namespace ArtinAllFields.Gal.Count
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module Finset
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} {v w : F.Prime}
  {s : Set (Y n b S)} {J : Finset F.Prime} {r r' : ℤ}

theorem sum_full (z : Point (Y n b S)) (J : Finset F.Prime) :
    ∑ v ∈ (wildLev F).primes ∪ J, (full n v - finrank z.k (lie z v)) = F.d * ((n + 1) * (n + 2)) + (n + 1) * tamePrimeCount J := by
  have e (v : F.Prime) : full n v - finrank z.k (lie z v) = if Wild v then (v.place.locDeg F.G * β n : ℤ) else n + 1 := by
    by_cases h : Wild v
    · rw [lie, if_pos h, finrank_tri]; simp [full, h]; ring
    · rw [lie, if_neg h]; simp [full, h, finrank_matrix]; ring
  have a : {v ∈ (wildLev F).primes ∪ J | Wild v} = (wildLev F).primes := by ext; simp +contextual [mem_wildLev]
  have c : {v ∈ (wildLev F).primes ∪ J | ¬ Wild v} = {v ∈ J | ¬ Wild v} := by ext; simp +contextual [mem_wildLev]
  rw [sum_congr rfl fun v _ => e v, sum_ite, a, c, ← sum_mul, ← Nat.cast_sum, ← sum_fiberwise (wildLev F).primes up]
  have := two_β n
  zify at this
  simp only [sum_locDeg, sum_const, card_univ, Fintype.card_bool, tamePrimeCount, nsmul_eq_mul]
  push_cast
  linear_combination F.d * this

theorem count (h : IsFree J z) {Z : Type} [AddCommGroup Z] [Module z.k Z] [FiniteDimensional z.k Z] (π : Z →ₗ[z.k] Y n b S → z.k)
    (hπ : ∀ x, π x ∈ Der z.f (ts n b S)) (Q : F.Prime → Z × Mat n z.k → Prop) (l : F.Prime → ℤ)
    (H : ∀ v, Wild v ∨ v ∈ J → Cut z.k (·.2 ∈ lie z v) (Q v) (full n v - l v))
    (K : ∀ x (m : F.Prime → Mat n z.k), (∀ v, Wild v → m v ∈ tri n z.k (up v)) → (∀ v, Wild v ∨ v ∈ J → Q v (x, m v)) →
      (∀ v, Wild v ∨ v ∈ J → Kills z v (π x, m v)) ∧ (π x = 0 → x = 0)) :
    finrank z.k Z + ∑ v ∈ (wildLev F).primes ∪ J, l v ≤ expectedDimension n S := by
  have sf := sum_full z J
  have mT (v) : v ∈ (wildLev F).primes ∪ J ↔ Wild v ∨ v ∈ J := by simp [mem_wildLev]
  generalize (wildLev F).primes ∪ J = T at sf mT ⊢
  obtain ⟨V, _, _, _, e, e1, e2, e3, e4⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module z.k V) (_ : FiniteDimensional z.k V)
      (e : F.Prime → V →ₗ[z.k] Mat n z.k), finrank z.k V = ∑ v ∈ T, finrank z.k (lie z v) ∧ (∀ x, ∀ v ∈ T, e v x ∈ lie z v) ∧
        (∀ x, ∀ v ∉ T, e v x = 0) ∧ ∀ x, (∀ v, e v x = 0) → x = 0 := by
    refine ⟨∀ v : T, lie z v, inferInstance, inferInstance, inferInstance,
      fun v => if m : v ∈ T then (lie z v).subtype ∘ₗ LinearMap.proj (φ := fun v : T => lie z v) ⟨v, m⟩ else 0, ?_,
      fun x v m => by simp [m], fun x v m => by simp [m], fun x e => funext fun v => by simpa using e v⟩
    rw [finrank_pi_fintype, ← sum_coe_sort T]
  have := finite_fib h.p_mem J
  have c := (Cut.all T fun v m => (H v ((mT v).1 m)).comap (LinearMap.id.prodMap (e v))).trans (Q' := (· = 0))
    (((cut_sub ((upt n b S).fib z.f J)).comap (π.prodMap (.pi e))).imp le_rfl ?_)
  · have a := c.finrank_le.2
    have le := h.le
    rw [finrank_prod, e1] at a
    rw [sum_sub_distrib] at a sf
    zify at le; push_cast at a; linarith
  rintro ⟨x, y⟩ i ⟨-, q⟩
  have t (v) (hv : Wild v) : e v y ∈ tri n z.k (up v) := by simpa [lie, hv] using e2 y v ((mT v).2 (.inl hv))
  obtain ⟨k, inj⟩ := K x (e · y) t fun v m => q v ((mT v).2 m) (e2 y v ((mT v).2 m))
  replace i := i ⟨hπ x, t, fun v a c => e3 y v (by simp [mT, a, c]), fun v m i => ?_, fun v m g hg i l => ?_⟩
  · exact Prod.ext (inj (congrArg Prod.fst i)) (e4 y (congrFun (congrArg Prod.snd i)))
  · by_cases hv : Wild v
    · rw [(isLocPt_universalPoint n b S).η_zero v fun a => a.1.not_wild hv]; exact d_zero (hπ x)
    · exact (k v (.inr m)).2 hv i
  · exact congrFun₂ (sub_eq_zero.1 ((dev_eq_matrixDerivative _).symm.trans (congrFun (k v m).1 ⟨g, hg⟩))) i l

theorem sum_loss (h : IsFree J z) (l : F.Prime → ℤ) (H : ∀ v, Wild v ∨ v ∈ J → Loss z v s (l v)) :
    z.tangentDim (s ∪ ts n b S) + ∑ v ∈ (wildLev F).primes ∪ J, l v ≤ expectedDimension n S :=
  have := finite_Der h.p_mem (s ∪ ts n b S)
  count h (Der z.f (s ∪ ts n b S)).subtype (fun x => d_anti x.2 Set.subset_union_right) (fun v x => Kills z v (x.1, x.2)) l
    (fun v m => (Cut.comap (H v m) ((Submodule.subtype _).prodMap .id)).imp le_rfl fun x i m => i ⟨x.1.2, m⟩)
    fun _ _ _ q => ⟨q, fun e => Subtype.ext e⟩

variable (z v) in
def tameTangentMap : (Y n b S → z.k) × Mat n z.k →ₗ[z.k] (Fin (n + 1) → z.k) × Mat n z.k :=
  (LinearMap.funLeft _ _ ((upt n b S).η v) ∘ₗ .fst ..).prod (.proj ⟨_, frob_mem v⟩ ∘ₗ dev z v)

theorem kills_deep (hp : (p : Y n b S) ∈ z.ker) (hv : Deep v) {x} (hd : x.1 ∈ Der z.f (ts n b S)) (e : tameTangentMap z v x = 0) : Kills z v x :=
  ⟨dev_eq_zero_of_frob hp hv hd (congrFun (congrArg Prod.fst e)) (congrArg Prod.snd e), fun _ => congrFun (congrArg Prod.fst e)⟩
theorem full_tame (z : Point (Y n b S)) (hv : ¬ Wild v) : full n v = finrank z.k ((Fin (n + 1) → z.k) × Mat n z.k) := by
  simp [full, hv, finrank_matrix]; ring

theorem loss_deep (hp : (p : Y n b S) ∈ z.ker) (hv : Deep v) (U : Submodule z.k ((Fin (n + 1) → z.k) × Mat n z.k))
    (H : ∀ d ∈ Der z.f (s ∪ ts n b S), ∀ m, tameTangentMap z v (d, m) ∈ U)
    (le : finrank z.k U + r ≤ finrank z.k ((Fin (n + 1) → z.k) × Mat n z.k)) : Loss z v s r :=
  ((cut_sub U).comap (tameTangentMap z v)).imp (by rw [full_tame z hv.not_wild]; omega) fun _ i m =>
    kills_deep hp hv (d_anti m.1 Set.subset_union_right) (i (H _ m.1 _))

variable (ok : Ok n b S)
include ok

theorem deep_of_mem (h : IsFree J z) (m : v ∈ J) (hv : ¬ Wild v) : Deep v := (ok.deep _ (S.mem_primes.1 (h.subset m))).resolve_left hv
def basis (hv : Wild v) : LocBasis v := (nonempty_locBasis ok.base.f1 hv).some
theorem deg_sq (hv : Wild v) : 100 * β n ^ 2 ≤ v.place.locDeg F.G := by
  refine le_trans ?_ (ok.base.deg_ge _ hv)
  rw [show (n + 1) ^ 4 = ((n + 1) ^ 2) ^ 2 by ring]
  gcongr; nlinarith [two_β n]
theorem deg_big (hv : Wild v) : β n + n + 20 ≤ v.place.locDeg F.G := by
  have := deg_sq ok hv
  have := card_roots n true
  have := Nat.le_self_pow two_ne_zero (β n)
  omega

variable (h : IsFree J z)
include h

theorem loss_nonneg (m : Wild v ∨ v ∈ J) : Loss z v z.ker 0 := by
  by_cases hv : Wild v
  swap; · exact loss_deep h.p_mem (deep_of_mem ok h (m.resolve_left hv) hv) ⊤ (by simp) (by simp)
  by_cases i : z.pt.Indep v
  · exact loss_zero h.p_mem hv (basis ok hv) (indep_distinct hv i)
  · exact (loss_dep h.p_mem hv (basis ok hv) i).mono le_rfl (by have := deg_big ok hv; omega)

theorem sum_loss_ker (A : Finset F.Prime) (l : F.Prime → ℤ) (H : ∀ v ∈ A, (Wild v ∨ v ∈ J) ∧ Loss z v z.ker (l v)) :
    z.tangentDim (z.ker ∪ ts n b S) + ∑ v ∈ A, l v ≤ expectedDimension n S := by
  have := sum_loss (s := z.ker) h (fun v => if v ∈ A then l v else 0) fun v m => by
    split_ifs with a
    exacts [(H v a).2, loss_nonneg ok h m]
  rwa [sum_ite_mem, inter_eq_right.2 fun v m => by simpa [mem_wildLev] using (H v m).1] at this

theorem Loss.one (a : Loss z v z.ker r) (m : Wild v ∨ v ∈ J) : z.tangentDim (z.ker ∪ ts n b S) + r ≤ expectedDimension n S := by
  simpa using sum_loss_ker ok h {v} (fun _ => r) (by simp [a, m])
theorem Loss.two (a : Loss z v z.ker r) (m : Wild v ∨ v ∈ J) (a' : Loss z w z.ker r') (m' : Wild w ∨ w ∈ J) (ne : v ≠ w) :
    z.tangentDim (z.ker ∪ ts n b S) + (r + r') ≤ expectedDimension n S := by
  simpa [ne, ne.symm] using sum_loss_ker ok h {v, w} (fun u => if u = v then r else r') (by simp [a, m, a', m', ne.symm])

theorem loss_root_ker {α : Root F n} (hα : (upt n b S).rootIdeal α ≤ z.ker) : Loss z α.v z.ker (α.v.place.locDeg F.G + 1) := by
  by_cases i : z.pt.OnlyRel α.v α.i α.k
  · exact (loss_root h.p_mem hα (basis ok α.wild) i).mono hα le_rfl
  · exact (loss_root_dep h.p_mem hα (basis ok α.wild) i).mono le_rfl (by have := deg_big ok α.wild; omega)

omit ok h
theorem tangentDim_le_union_ts_add (hp : (p : Y n b S) ∈ z.ker) (s) : z.tangentDim s ≤ z.tangentDim (s ∪ ts n b S) + n := by
  classical
  exact (Point.tangentDim_le_union hp s (univ.image (upt n b S).t)).trans (add_le_add (by simp) (card_image_le.trans (by simp)))
theorem dim_le (hp : (p : Y n b S) ∈ z.ker) : z.dim ≤ z.tangentDim (z.ker ∪ ts n b S) + n := (Point.tangentDim_ker hp).ge.trans (tangentDim_le_union_ts_add hp _)
theorem dim_eq (h0 : I0 n b S ≤ z.ker) : z.tangentDim (z.ker ∪ ts n b S) = z.dim := by
  rw [Set.union_eq_left.2 fun _ m => h0 (Ideal.subset_span (.inr m)), Point.tangentDim_ker (h0 p_mem_I0)]

end ArtinAllFields.Gal.Count
