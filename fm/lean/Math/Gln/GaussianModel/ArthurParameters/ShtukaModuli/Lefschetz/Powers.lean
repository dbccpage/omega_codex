import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Completion
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Defs
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Pullback

namespace ArthurParameters.Carrier.Flags
open Filter RamanujanBound Variety
variable {k : Type} [Field k] {X : Variety k} [X.Projective]

theorem eventually_near (K : Ideal X.A) [X.Homog K] :
    ∀ᶠ n : ℕ in atTop, ∀ (x : X.Point) (a : X.Form), (∀ y ≤ x, K ≤ y.ideal → a.val ∈ y.ideal) → a.val ^ n ∈ x.near K := by
  obtain ⟨m, le⟩ := K.exists_radical_pow_le_of_fg K.radical.fg_of_isNoetherianRing
  refine (eventually_ge_atTop m).mono fun n l x a h => by_contra fun ne => ?_
  obtain ⟨P, _, lP, d⟩ := K.exists_le_prime_disjoint (x.forms ⊔ .powers a.val) <| Set.disjoint_left.2 fun b m h => by
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 h
    have : s.val * a.val ∈ K.radical := ⟨j + 1, K.mem_of_dvd ⟨s.val ^ j * a.val, by ring⟩ m⟩
    exact ne ⟨s ^ n, mt (x.isPrime.mem_of_pow_mem n) hs, by simpa [mul_pow] using le (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow this n))⟩
  have le : X.core P ≤ x.ideal := le_of_forms fun s m => by_contra fun n => d.notMem_of_mem_left (core_le m) (Submonoid.mem_sup_left ⟨s, n, rfl⟩)
  exact d.notMem_of_mem_left (core_le (h ⟨X.core P, fun l => x.relevant (l.trans le)⟩ le (le_core.2 lP))) (Submonoid.mem_sup_right (Submonoid.mem_powers _))

theorem exists_glued {ι : Type} [Finite ι] {I : Ideal X.A} [X.Homog I] (s : ι → X.Form) (K : ι → Ideal X.A) [∀ i, X.Homog (K i)]
    (cover : ∀ x ∈ X.zeros I, ∃ i, (s i).val ∉ x.ideal) (cut : ∀ {i x y}, x ∈ X.zeros I → (s i).val ∉ x.ideal → y ≤ x → (y ∈ X.zeros I ↔ K i ≤ y.ideal))
    (agree : ∀ {i j x}, x ∈ X.zeros I → (s i).val ∉ x.ideal → (s j).val ∉ x.ideal → K i ≤ x.near (K j)) :
    ∃ J, X.Homog J ∧ X.zeros J = X.zeros I ∧ ∀ {i x}, x ∈ X.zeros I → (s i).val ∉ x.ideal → J ≤ x.near (K i) ∧ K i ≤ x.near J := by
  obtain ⟨J, _, hJ⟩ : ∃ J, X.Homog J ∧ ∀ a : X.Form, a.val ∈ J ↔ ∀ i, ∀ x ∈ X.zeros I, (s i).val ∉ x.ideal → a.val ∈ x.near (K i) :=
    ⟨X.core (⨅ (i) (x) (_ : x ∈ X.zeros I) (_ : (s i).val ∉ x.ideal), x.near (K i)), inferInstance, fun a => by simp only [mem_core a.mem, Ideal.mem_iInf]⟩
  have le {i x} (z : x ∈ X.zeros I) (h : (s i).val ∉ x.ideal) : J ≤ x.near (K i) := le_of_forms fun a m => (hJ a).1 m i x z h
  refine ⟨J, ‹_›, Set.ext fun x => ⟨fun z => le_of_forms fun a m => ?_, fun z a m => ?_⟩, fun {i x} z h => ⟨le z h, le_of_forms fun a ha => ?_⟩⟩
  · obtain ⟨n, h⟩ := (eventually_all.2 fun i => eventually_near (K i)).exists
    exact x.isPrime.mem_of_pow_mem n (z ((hJ (a ^ n)).2 fun i x z hx => h i x a fun y l k => (cut z hx l).2 k m))
  · obtain ⟨i, h⟩ := cover x z
    obtain ⟨u, hu, m⟩ := le z h m
    exact (x.isPrime.mem_or_mem ((cut z h le_rfl).1 z m)).resolve_left hu
  obtain ⟨n, near⟩ := (eventually_all.2 fun j => eventually_near (X.core (Submodule.comap (LinearMap.toSpanSingleton X.A X.A a.val) (K j)))).exists
  refine ⟨s i ^ n, mt (x.isPrime.mem_of_pow_mem n) h, (hJ (s i ^ n * a)).2 fun j x z hx =>
    (near j x (s i) fun y l m => by_contra fun hy => ?_).imp fun u => .imp_right fun m => by simpa [mul_assoc] using core_le m⟩
  obtain ⟨u, hu, k⟩ := agree ((cut z hx l).2 ((le_core.2 fun _ => (K j).mul_mem_right a.val).trans m)) hy (mt (@l _) hx) ha
  exact hu (m ((mem_core u.mem).2 k))

theorem exists_exponents {ι : Type} [Finite ι] {c p : ℕ} (hp : 1 < p) (t : ι → Fin c → X.Form) :
    ∃ e : Fin c → ℕ, ∀ j i (x : X.Point) (a : X.Form), (∀ y ≤ x, (∀ l < j, (t i l).val ∈ y.ideal) → a.val ∈ y.ideal) →
      a.val ^ p ^ e j ∈ x.near (Ideal.span ((fun l => (t i l).val ^ p ^ e l) '' Set.Iio j)) := by
  choose f h using fun (j : Fin c) (e : ∀ l < j, ℕ) => ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually (eventually_all.2 fun i =>
    eventually_near (.span (.range fun l : Set.Iio j => (t i l ^ p ^ e l l.2).val)))).exists
  obtain ⟨e, fix⟩ : ∃ e : Fin c → ℕ, ∀ j, e j = f j fun l _ => e l := ⟨_, wellFounded_lt.fix_eq f⟩
  refine ⟨e, fun j i x a z => ?_⟩
  rw [fix j, Set.image_eq_range]
  exact h j (fun l _ => e l) i x a fun y l m => z y l fun l lt => y.isPrime.mem_of_pow_mem (p ^ e l) (m (Ideal.subset_span ⟨⟨l, lt⟩, rfl⟩))

theorem exists_data (p : ℕ) [hp : Fact p.Prime] [CharP k p] [IsDomain X.A] {I : Ideal X.A} [X.Homog I] {w : X.G ≃+ ℤ} {c : ℕ} (F : Flag X I (w.symm 1) c)
    (pol : X.Polarises (w.symm 1)) (smooth : X.SmoothAlong I) (lef : X.WeakLefschetz₃ I) (dim_eq : X.dim = 2 + c) (dim_le : ∀ x ∈ X.zeros I, x.dim ≤ 2) :
    ∃ D : Data X, X.zeros D.I = X.zeros I := by
  obtain ⟨n, s, hs, cover⟩ := exists_forms_of_closed (isClosed_zeros I) (P := (· ∈ Set.range F.s)) fun x z =>
    let ⟨_, l, max⟩ := x.exists_isMax; let ⟨i, h⟩ := F.cover (mem_zeros_of_le z l) max; ⟨_, mt (@l _) h, i, rfl⟩
  choose ι hs using hs
  obtain rfl := funext hs
  obtain ⟨e, he⟩ := exists_exponents hp.out.one_lt fun i j => ⟨_, _, F.mem (ι i) j⟩
  have : CharP X.A p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have agree {i i' x} (j) (z : x ∈ X.zeros I) (h : (F.s (ι i)).val ∉ x.ideal) (h' : (F.s (ι i')).val ∉ x.ideal) :=
    he j i x ⟨_, _, sub_mem (X.mul_mem (F.s (ι i')).mem (F.mem (ι i) j) rfl) (X.mul_mem (F.s (ι i)).mem (F.mem (ι i') j) (by abel))⟩ fun y l m => by
      obtain ⟨x, l', max, h⟩ := Point.exists_isMax_notMem (x.isPrime.mul_notMem h h')
      rw [x.isPrime.mul_mem_iff_mem_or_mem, not_or] at h
      exact F.agree (mem_zeros_of_le z l') max h.1 h.2 (l.trans l') m
  simp only [sub_pow_char_pow] at agree
  have pos (j) : 0 < p ^ e j := Nat.pow_pos hp.out.pos
  let K i := Ideal.span (.range fun j => F.t (ι i) j ^ p ^ e j)
  have mem (i j) : F.t (ι i) j ^ p ^ e j ∈ K i := Ideal.subset_span ⟨j, rfl⟩
  have homog (i) : X.Homog (K i) := X.homog_span (Set.forall_mem_range.2 fun j => ⟨_, X.pow_mem (F.mem _ j) _⟩)
  obtain ⟨J, _, eq, near⟩ := exists_glued (I := I) _ K cover (fun {i x y} z h l => by
      obtain ⟨_, l', max, h⟩ := Point.exists_isMax_notMem h
      rw [F.cut (mem_zeros_of_le z l') max h (l.trans l'), Ideal.span_le, Set.range_subset_iff]
      exact forall_congr' fun j => (y.isPrime.pow_mem_iff_mem _ (pos j)).symm)
    fun {i i' x} z h h' => Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => by
      have := Point.near_mono (T := K i') (Ideal.span_mono (Set.image_subset_range ..)) (agree j z h' h)
      rw [mul_pow, mul_pow, Submodule.sub_mem_iff_right _ (Point.le_near ((K i').mul_mem_left _ (mem i' j)))] at this
      exact Point.near_of_smul (s := F.s (ι i') ^ p ^ e j) (mt (x.isPrime.mem_of_pow_mem (p ^ e j)) h') this
  exact ⟨⟨w, pol, c, _, fun i => F.s (ι i), fun i => F.t (ι i), fun _ => F.mem _, (p ^ e ·), pos, J, fun z => cover _ (eq.le z), fun z h => (near (eq.le z) h).1,
    fun j z h => (near (eq.le z) h).2 (mem _ j), fun j z => agree j (eq.le z), dim_eq, eq ▸ dim_le, fun x z => smooth x (eq.le z), lef.of_zeros_eq eq.symm⟩, eq⟩

end ArthurParameters.Carrier.Flags
