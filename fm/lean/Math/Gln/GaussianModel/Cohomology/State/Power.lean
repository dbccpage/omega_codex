import Gln.GaussianModel.Cohomology.State.ProductsOfCopies
import Gln.GaussianModel.Cohomology.State.WildSheaf
import Gln.GaussianModel.Cohomology.Formula.Main

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Formula Angles Window Filter
open RamanujanBound (IsHard)
open scoped TensorProduct
variable {k R E B : Type} [Field k] [OpField R] [Algebra k R] [OpField E] [Algebra k E] [Ring B] [Algebra k B] {X : RamanujanBound.Variety k} [X.Projective] {r L m n : ℕ}
  {K : GenericBundleRepresentationTester k R r L}

structure IsPower (μ : B →ₐ[k] E) (v : E) (γ : Fin m → Laurent.Sym) (C : Set Site) (ν : Power k m B →ₐ[k] E) : Prop where
  spread : Spread γ C
  lies : Lies C v
  lies_rep (b) : Lies C (μ b)
  slot (i) : ν.comp (slot k i) = (copy k (γ i)).comp μ

def Imitable (W : Window X B) (φ : R →ₒ[k] E) (μ : B →ₐ[k] E) (v : E) : Prop := ∀ (m : ℕ) {J : Type 1} [Finite J] (T : J → R ⊗[k] Power k m B),
  ∃ (ρ : Power k m B →ₐ[k] R) (γ : _) (C : _) (ν : _), IsPower μ v γ C ν ∧ (∀ i, W.Regular (ρ.comp (slot k i)) 1) ∧ ∀ j, letI P := (Pairing.sites k E).comap φ.alg (.id k E)
    ‖v‖ ^ m * ‖(Pairing.sites k R).rep (.id k R) ρ (T j)‖ ≤ ‖P.right (spread γ fun _ => v) * P.rep (.id k R) ν (T j)‖

theorem Probe.rank_unit {F C I : Type} [Fintype I] (a : I → F) (b : I → C) (c : F → E) (α : C → E) :
    Probe.rank ⟨fun s (_ _ : Unit) => a s, b⟩ c α = ‖∑ s, (Pairing.sites k E).left (c (a s)) * (Pairing.sites k E).right (α (b s))‖ := by
  rw [Probe.rank, mrank_unique]; rfl

theorem Obeys.mul_apart {ω ω' : R → E} (h : Obeys K n ω) (add : ∀ f g, ω' (f + g) = ω' f + ω' g) (g : Laurent.Sym) {u : E} (i : u * u = u)
    (e : ∀ f ∈ homAlg k K.S K.z, ω' f = g • ω f * u) (a : ∀ f ∈ homAlg k K.S K.z, g • ω f ⫫ u) : Obeys K n ω' where
  add := add
  mul p q := by rw [e _ p, e _ q, e _ (mul_mem p q), (a _ q).commute.symm.mul_mul_mul_comm, i, ← smul_mul', h.mul p q]
  rel := by
    have n {f} (m : f ∈ homAlg k K.S K.z) : ‖ω' f‖ = ‖ω f‖ * ‖u‖ := by rw [e f m, (a f m).rank_mul, rank_smul]
    rw [n (e_mem K 1), n (pos_mem K), n (neg_mem K), ← add_mul]; exact mul_le_mul_of_nonneg_right h.rel (norm_nonneg _)
  onto l := let ⟨y, q⟩ := h.onto l; ⟨g • y, by
    simp only [e _ (e_mem ..), e _ (mul_mem (e_mem ..) (x_mem ..)), ← q, Finset.smul_sum, Finset.sum_mul, smul_mul', mul_assoc, Pi.smul_apply]⟩

variable [IsHard (lin R)] [Saturated R] {S : X.System (Fin (r + 1))} (long : Long S n) (lt : n < L) (φ : R →ₒ[k] E)
include lt

theorem imitable_of_formula {C} (c : C.Countable) (d : Disjoint K.S C) {U V} (fo : IsFormula (words (φ ∘ K.z) (lying E C)) U V)
    (mo : Moderate (ratWords K.S (φ ∘ K.z)) (φ K.pos) (φ K.neg) 6 0 U V) {p q y u v : E} (pres : Presents U V p q) (ob : Obeys K n (p * φ · * q))
    {α} (tr : Truncates (k := k) K.e K.x α) {μ : Ray.Alg S n →ₐ[k] E} (lies : Lies (K.S ∪ C) ((p, q), y, v, ⇑μ))
    (e : ∀ b, y * (v * μ (toAlg S n b)) = p * φ (α b) * q ∧ u * (p * φ (α b) * q) = v * μ (toAlg S n b)) (pos : 0 < ‖v‖) : Imitable long.window φ μ v := by
  intro m J _ T
  choose I _ a b eT using fun j => exists_terms (T j)
  choose lift sec using toAlg_surjective S (n := n)
  obtain ⟨A, t, la⟩ := exists_lies fun s : Σ j, I j => a s.1 s.2
  obtain ⟨γ, sp, dT⟩ := exists_spread (K.rep.countable.union c) t m
  obtain ⟨lpq, rest⟩ := lies_prod.1 lies
  obtain ⟨lp, lq⟩ := lies_prod.1 lpq
  simp only [lies_prod] at rest
  obtain ⟨ly, lv, lμ⟩ := rest
  have lm {x y : E} : Lies (K.S ∪ C) x → Lies (K.S ∪ C) y → Lies (K.S ∪ C) (x * y) := (lying E _).mul_mem
  have lφ {f} (h : f ∈ homAlg k K.S K.z) : Lies (K.S ∪ C) (φ f) := φ.lies_iff.2 (Lies.mono h.1 Set.subset_union_left)
  have lω {f} (h : f ∈ homAlg k K.S K.z) := lm (lm lp (lφ h)) lq
  have hom := tr.induction _ (e_mem K) (x_mem K)
  have sub (i) : γ i '' K.S ⊆ γ i '' (K.S ∪ C) := Set.image_mono Set.subset_union_left
  obtain ⟨Ω, eΩ⟩ : ∃ Ω : R →+ E, ∀ f, (spread γ fun _ => p) * φ f * (spread γ fun _ => q) = Ω f := ⟨.mk' (_ * φ · * _) (by simp [mul_add, add_mul]), fun _ => rfl⟩
  have key {f : Fin m → R} (h : ∀ i, f i ∈ homAlg k K.S K.z) : Ω (spread γ f) = spread γ fun i => p * φ (f i) * q := by
    rw [← eΩ, show φ (spread γ f) = spread γ fun i => φ (f i) by simp [spread, map_lprod], sp.mul (fun _ => lp) fun i => lφ (h i), sp.mul (fun i => lm lp (lφ (h i))) fun _ => lq]
  have dg : Degenerates K γ A Ω := fun f h ε ep => by
    simpa only [← funext eΩ, map_one, mul_one] using! exists_degeneration_power K.rep φ.toOpHom c d fo (by simp) mo pres lpq γ sp t dT f (fun _ _ _ => (h ..).1)
      (fun _ _ _ i j => (mem_homAlg.1 (h ..)).2 (i, j)) ep
  have one (i) : ∃ u, u * u = u ∧ ∀ f ∈ homAlg k K.S K.z, Ω (γ i • f) = γ i • (p * φ f * q) * u ∧ γ i • (p * φ f * q) ⫫ u := by
    have l (j) : Lies (K.S ∪ C) (if j = i then 1 else p * q) := by split_ifs; exacts [.of_fixed smul_one, lm lp lq]
    refine ⟨_, (sp.mul l l).trans (by simp +contextual [pres.idem]), fun f h => ⟨?_, ((lω h).image _).apart (lies_spread {i}ᶜ l (by simp)) ?_⟩⟩
    · rw [← spread_single, key fun j => by rw [Pi.mulSingle_apply]; split_ifs; exacts [h, one_mem _]]
      exact orderedProd_eq_mul i (by simp) fun j n => ⟨by simp [n], sp.commute (lω h) (l j) n.symm⟩
    · exact Set.disjoint_iUnion₂_right.2 fun _ n => sp (.symm n)
  choose w idem eq ap using one
  have nv : ‖p * φ (α 1) * q‖ = ‖v‖ := by
    have := e 1; simp only [map_one, mul_one] at this
    exact le_antisymm (this.1 ▸ rank_mul_le_right ..) ((congrArg _ this.2).ge.trans (rank_mul_le_right ..))
  have up : ‖Ω (spread γ fun _ => α 1)‖ = ‖v‖ ^ m := by rw [key fun _ => hom 1, sp.norm fun _ => lω (hom 1), nv, Fin.prod_const]
  have mul {f g} (a : f ∈ homAlg k K.S K.z) (b : g ∈ homAlg k K.S K.z) : Ω (spread γ fun _ => f) * Ω (spread γ fun _ => g) = Ω (spread γ fun _ => f * g) := by
    rw [key fun _ => a, key fun _ => b, key fun _ => mul_mem a b, sp.mul (fun _ => lω a) fun _ => lω b, ob.mul a b]
  have down := norm_sub_idem (by rw [mul (one_mem _) (one_mem _), mul_one]) (by rw [mul (hom 1) (hom 1), ← tr.mul, mul_one]) (by rw [mul (one_mem _) (hom 1), one_mul])
    (by rw [mul (hom 1) (one_mem _), mul_one]) (e := Ω (spread γ fun _ => 1)) (f := Ω (spread γ fun _ => α 1))
  rw [spread_one, up, ← map_sub] at down
  obtain ⟨ρ, comm, reg, le⟩ := Degenerates.rank_prod_le_mrank (fun i j n => (sp n).mono (sub i) (sub j)) dg (fun i => (dT i).mono_left (sub i))
    (fun i => ob.mul_apart (by simp) (γ i) (idem i) (eq i) (ap i)) lt long tr (fun i b z => by rw [eq i _ (hom b), ← (e b).1]; simp [z]) (pow_pos pos m) up down
    (fun j => ⟨fun s (_ _ : Unit) => a j s, fun s i => lift (b j s i)⟩) fun j s _ _ => la.apply ⟨j, s⟩
  obtain ⟨σ, sσ, tσ⟩ := exists_joint ρ comm
  obtain ⟨ν, sν, tν⟩ := exists_joint (fun i => (copy k (γ i)).comp μ) fun i j n a b => sp.commute (lμ.apply a) (lμ.apply b) n
  refine ⟨σ, γ, _, ν, ⟨sp, lv, lμ.apply, sν⟩, fun i => sσ i ▸ reg i, fun j => le_of_eq_of_le ?_ ((le j).trans ?_)⟩
  · simp only [Probe.rank_unit (k := k), eT, map_sum, Pairing.rep_tmul, tσ, sec, AlgHom.id_apply, id]
  have off {x : Fin m → E} (l : ∀ i, Lies (K.S ∪ C) (x i)) : Lies Aᶜ (spread γ x) := lprod_mem (H := lying E _) fun i => ((l i).image _).mono (dT i).subset_compl_right
  have la' (s) := φ.lies_iff.2 (la.apply ⟨j, s⟩)
  have move {x} (l : Lies (K.S ∪ C) x) (s) := (Apart.commute ⟨A, la' s, off fun _ => l⟩).left_comm
  have := Probe.mrank_eq ⟨fun s (_ _ : Unit) => a j s, b j⟩ (c := φ) (α := fun b => spread γ fun i => v * μ (b i)) 1 (by simpa using la') fun _ => off fun _ => lm lv (lμ.apply _)
  simp only [mrank_unique, Probe.rank_unit (k := k), Probe.mat, Matrix.map_apply, Matrix.of_apply, one_smul, id] at this ⊢
  refine le_of_eq_of_le (congrArg norm ?_) (((rank_mul_le_right (spread γ fun _ => y) _).trans this.le).trans_eq (congrArg norm ?_))
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := key fun i => hom (lift (b j s i))
    simp only [← (e _).1, sec] at this
    rw [← move ly, sp.mul (fun _ => ly) fun _ => lm lv (lμ.apply _), ← this, ← eΩ, ← eΩ, map_mul, ← move lp, mul_assoc]; rfl
  · simp only [eT, map_sum, Finset.mul_sum, Pairing.rep_tmul, tν, ← sp.mul (fun _ => lv) fun _ => lμ.apply _, map_mul]
    exact Finset.sum_congr rfl fun s _ => ((Pairing.sites k E).commute ..).left_comm _

variable [X.IsSmooth] {long}

theorem Restricted.exists_imitable (D : Restricted K long.window) (np : 0 < n) {T} {w : ClassSpace X E} (H : long.window.Trial T w) : letI W := long.window
    ∃ μ v, W.Regular μ v ∧ W.cl μ v = (2⁻¹ : ℝ) • ClassSpace.map φ.alg (W.cl D.right D.t) + w * ClassSpace.map φ.alg D.κ.1 ∧
      ‖v‖ = ‖D.t‖ / 2 + ClassSpace.chi (w * ClassSpace.map φ.alg (W.cl D.left D.t)) ∧ (0 < ‖v‖ → Imitable W φ μ v) := by
  obtain ⟨A, c, lq⟩ := exists_lies D.q
  obtain ⟨Q, fix, off, map, cap⟩ := exists_pairing E X (K.rep.countable.union c)
  obtain ⟨α, tr⟩ := exists_truncates (k := k) K.homs np
  have cap' (x : ClassSpace X R) : ClassSpace.cap (Q.comap (.id k E) φ.alg) (.id X) w x = w * ClassSpace.map φ.alg x := by rw [← ClassSpace.cap_map, cap, ClassSpace.map_id]
  have map' (x : ClassSpace X R) : ClassSpace.map (Q.comap (.id k E) φ.alg).right x = ClassSpace.map φ.alg x := by rw [Pairing.comap_right, ← ClassSpace.map_map, (map _).2]
  have off' (x) : Lies K.Sᶜ ((Q.comap (.id k E) φ.alg).left x) := (off x).mono (by simp)
  have fix' {f} (l : Lies (K.S ∪ A) f) : (Q.comap (.id k E) φ.alg).right f = φ f := fix _ (φ.lies_iff.2 l)
  generalize Q.comap (.id k E) φ.alg = P at *
  have fixS {f} (l : Lies K.S f) := fix' (l.mono Set.subset_union_left)
  obtain ⟨reg, cl⟩ := trial_diagonal P H D.regular₂ D.cl₂
  refine ⟨_, _, reg, by rw [cl, cap', map'], by rw [Trial.norm H P (regular_prod.1 D.regular₂).1, cap'], ?_⟩
  obtain ⟨U, p, fo, pres, ob, mo, y, u, e⟩ := D.exists_formula P H
  have eq := fix' (lq.mono Set.subset_union_right)
  have eV : along (P.right : R →+* E) D.V = along φ.toRingHom D.V := by
    rw [← (D.presents.along _).inf_pre, ← (D.presents.along φ.toRingHom).inf_pre, along_top, along_top]; exact congr(_ ⊓ pre _ $eq)
  rw [show P.right ∘ K.z = φ ∘ K.z from funext fun j => fixS (lies_z j), eV] at fo mo
  rw [fixS (pos_mem K).1, fixS (neg_mem K).1] at mo
  rw [eV] at pres; rw [eq] at pres ob e
  have ev {γ : Type} [MulAction Laurent.Sym γ] {x : γ} {S} (l : Lies S x) : ∀ᶠ C in Site.large, Lies (C ∩ S) x :=
    let ⟨_, s, c, l⟩ := l.exists_countable; (Site.eventually_subset c).mono fun _ h => l.mono (Set.subset_inter h s)
  have coef : ∀ x ∈ Set.range P.left, ∀ᶠ C in Site.large, x ∈ (lying E (C \ K.S) : Set E) := Set.forall_mem_range.2 fun x => ev (off' x)
  obtain ⟨C, cC, top, bot, l, lμ⟩ := Site.exists_large ((fo.top.eventually_words coef).and ((fo.bot.eventually_words coef).and
    ((ev (Nominal.lies ((p, φ D.q), y, P.rep (.id k E) D.left T * P.right D.t))).and (ev (lies_linear (α := (P.right.comp D.right).toLinearMap) fun _ => Nominal.lies _)))))
  refine imitable_of_formula long lt φ (cC.mono Set.sdiff_subset) Set.disjoint_sdiff_right ⟨top, bot, fo.le⟩ (mo _ (words_mono (Set.range_subset_iff.2 off')) ?_) pres
    (ob.mul_apart (by simp [mul_add, add_mul]) 1 (mul_one 1) (fun f h => by simp [fixS h.1]) fun _ _ => Apart.one.symm) tr (y := y) (u := u)
    (Lies.mono (S := C ∩ .univ) (by simp only [lies_prod] at l ⊢; exact ⟨l.1, l.2.1, l.2.2, lμ⟩) (by simp)) fun b => ?_
  · simpa only [along_top] using! D.moderate.along K.rep D.formula _ (lying_subset_off φ.toOpHom)
  · have h := mem_homAlg.1 (tr.induction _ (e_mem K) (x_mem K) b)
    simpa only [D.hom_mul P tr, fixS h.1] using! e _ h.2

end GaussianCohomology.State
