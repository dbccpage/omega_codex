import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Main
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section

namespace Grand.Pack

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms QuaternionForms.SpecialPoints Lin.Sub Function

variable {R ι κ : Type} [Ring R] {K Ω : Lin} [Fintype ι] [Fintype κ]

section
variable (a : R →+* Op K) {σ : Matrix ι ι R} {Y : K.Sub Unit}

theorem act_apply (p : Matrix κ ι R) (u k) : act a p u k = ∑ i, a (p k i) (u i) := rfl

open Classical in
def mat (p : Matrix κ ι R) : K.Map ι κ := ⟨act a p, null a (p.fromCols (-1)), fun u w => by
  simp [Lin.Sub.Rel, funext_iff, act_apply, Matrix.one_apply, DFunLike.ite_apply, add_neg_eq_zero]⟩

def pre (p : Matrix κ ι R) (Y : K.Sub Unit) : K.Sub ι := (mat a p).preimage (Y.pow κ)

theorem mem_pre {p : Matrix κ ι R} {u} : u ∈ pre a p Y ↔ ∀ k, (fun _ => act a p u k) ∈ Y := by
  rw [pre, Lin.Map.mem_preimage, mem_pow]; rfl

theorem rk_pre [Ranked K] [DecidableEq ι] (i : σ * σ = 1) : rk (pre a σ Y) = Nat.card ι * rk Y := by
  have h : Involutive (mat a σ) := fun u => (act_mul a σ σ).symm.trans (by rw [i, act_one])
  have : pre a σ Y = (mat a σ).image (Y.pow ι) := by
    ext u; simp only [pre, Lin.Map.mem_preimage, Lin.Map.mem_image, h.eq_iff, exists_eq_right]
  rw [this, Lin.Map.rk_image_eq _ _ h.injective, rk_pow]

theorem comap_pre {μ : Type} [Fintype μ] (q : Matrix μ κ R) (f : Mat ι κ) :
    (pre a q Y).comap f = pre a (q * Matrix.of fun k i => (f.row k i : R)) Y := by
  have e u : act a (.of fun k i => (f.row k i : R)) u = f.app u := by ext; simp [act, Mat.app_eq_sum]
  ext u; simp only [mem_comap, mem_pre, act_mul, e]

end

variable (R) in
def HasUnits : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], ∃ U : ι → ι → R,
  (∀ i j k l, U i j * U k l = if j = k then U i l else 0) ∧ ∑ i, U i i = 1

theorem HasUnits.map {S : Type} [Ring S] (h : HasUnits R) (φ : R →+* S) : HasUnits S := fun ι _ _ _ =>
  let ⟨U, m, s⟩ := h ι
  ⟨fun i j => φ (U i j), fun _ _ _ _ => by simp only [← map_mul, m, apply_ite φ, map_zero], by rw [← map_sum, s, _root_.map_one]⟩

theorem hasUnits (E : Type) [OpField E] : HasUnits E := fun ι _ _ _ => let ⟨U, m, s, _⟩ := exists_matrix_units E ι; ⟨U, m, s⟩

variable [MulSemiringAction 𝔖 R] [Tensor K] [Tensor Ω] (a : R →ᵣ Op K) (b : R →ᵣ Op Ω)

theorem exists_pre [DecidableEq ι] (h : HasUnits R) (X : K.Sub ι) : ∃ (σ : Matrix ι ι R) (Y : _), σ * σ = 1 ∧ pre a.toRingHom σ Y = X := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨1, ⊥, one_mul 1, by ext u; simp [Subsingleton.elim u 0]⟩
  obtain ⟨U, m, s, o⟩ : ∃ U : ι → ι → R, (∀ i j k l, U i j * U k l = if j = k then U i l else 0) ∧ ∑ i, U i i = 1 ∧
      ∀ i j, Indep X (a (U i j)).graph := by
    obtain ⟨U, m, s⟩ := h ι
    obtain ⟨S, c, o⟩ := exists_on X
    obtain ⟨g, -, l⟩ := (Lies.of_fixed (x := (1 : Op K)) smul_one).exists_copy c (Nominal.lies fun i j => a (U i j))
    exact ⟨fun i j => g • U i j, by simp [← smul_mul', m], by simp [← Finset.smul_sum, s], fun i j =>
      On.indep o (Op.lies_iff.1 (by simpa using (l.apply i).apply j)) disjoint_compl_right⟩
  have key u j k l : a (U j k) (act a.toRingHom (.of fun j i => U i j) u l) = a (U j l) (u k) := by
    simp [act_apply, ← Op.mul_apply, ← map_mul, m, apply_ite a, DFunLike.ite_apply]
  refine ⟨.of fun j i => U i j, inter fun j => (mat a.toRingHom (.of fun k (_ : Unit) => U j k)).preimage X, ?_, ?_⟩
  · ext j l; by_cases e : j = l <;> simp [Matrix.mul_apply, Matrix.one_apply, m, e, s]
  have e j (y : K.M) : mat a.toRingHom (.of fun k (_ : Unit) => U j k) (fun _ => y) = fun k => a (U j k) y :=
    funext fun k => Fintype.sum_unique fun _ : Unit => a (U j k) y
  ext u
  simp only [mem_pre, mem_inter, Lin.Map.mem_preimage, e, key]
  refine ⟨fun h => ?_, fun h _ _ => Op.apply_mem (o ..) h⟩
  convert sum_mem (t := .univ) fun j _ => h j j
  ext k; rw [Finset.sum_apply, ← Op.sum_apply, ← map_sum, s]; simp

theorem perm_pre_le (g : 𝔖) (σ : Matrix κ ι R) (Y : K.Sub Unit) :
    perm g (pre a.toRingHom σ Y) ≤ pre a.toRingHom (σ.map (g • ·)) (perm g Y) := fun u m => by
  have := HasValue.matrix (x := (perm g).toSpec) (A := fun k i => a (σ k i)) (B := fun k i => a (g • σ k i)) (X := pre a.toRingHom σ Y)
    (Y := Y.pow κ) (by simp [HasValue]) (by simp [mem_pre, act_apply]) u m
  simpa [mem_pre, act_apply] using this

theorem exists_point_of_unit (h : HasUnits R) (f : K.Sub Unit → Ω.Sub Unit) (rank : ∀ B, rk (f B) = rk B)
    (copy : ∀ (g : 𝔖) B, f (perm g B) = perm g (f B))
    (le : ∀ c (A B : K.Sub Unit), (∀ u, (fun _ => u) ∈ A → (fun _ => a c u) ∈ B) → ∀ u, (fun _ => u) ∈ f A → (fun _ => b c u) ∈ f B) :
    ∃ x : Point K Ω, (∀ B, x B = f B) ∧ ∀ c, x (a c).graph = (b c).graph := by
  classical
  choose σ Y i e using fun (ι : Type) (_ : Finite ι) (X : K.Sub ι) => let _ := Fintype.ofFinite ι; exists_pre a h X
  let F {ι : Type} [Finite ι] (X : K.Sub ι) : Ω.Sub ι := let _ := Fintype.ofFinite ι; pre b.toRingHom (σ ι ‹_› X) (f (Y ι ‹_› X))
  have r {ι : Type} [Finite ι] (X : K.Sub ι) : rk (F X) = rk X := by
    let _ := Fintype.ofFinite ι
    exact (rk_pre _ (i ..)).trans (by rw [rank, ← rk_pre a.toRingHom (i ι ‹_› X), e])
  have l {ι κ : Type} [I : Fintype ι] [Fintype κ] {X : K.Sub ι} (q : Matrix κ ι R) (Z) (l : X ≤ pre a.toRingHom q Z) :
      F X ≤ pre b.toRingHom q (f Z) := fun u m => by
    obtain ⟨_, rfl⟩ : ∃ _ : Finite ι, I = .ofFinite ι := ⟨inferInstance, Subsingleton.elim ..⟩
    let _ := Fintype.ofFinite ι
    rw [← e ι ‹_› X] at l
    refine (mem_pre _).2 fun k => ?_
    rw [show q = q * σ ι ‹_› X * σ ι ‹_› X by rw [Matrix.mul_assoc, i, Matrix.mul_one], act_mul, act_apply, ← Finset.sum_fn]
    refine sum_mem fun j _ => le _ _ _ (fun y n => ?_) _ ((mem_pre _).1 m j)
    have := (mem_pre _).1 (@l (act a.toRingHom (σ ι ‹_› X) (Pi.single j y)) <| (mem_pre _).2 fun t => by
      rw [← act_mul, i, act_one, Pi.single_apply]; split; exacts [n, zero_mem (Y ..)]) k
    rw [← act_mul] at this
    simpa [act_apply, Pi.single_apply, apply_ite] using this
  refine ⟨⟨⟨⟨F, eq_of_le_of_rk_le le_top (by simp [r]), rk_eq_zero.1 (by simp [r]), fun {ι κ} _ _ m X Z h => ?_⟩, r⟩, fun {ι} _ g X => ?_⟩,
    fun B => ?_, fun c => ?_⟩
  · let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite ι
    rw [← e κ ‹_› Z, comap_pre] at h
    exact (l _ _ h).trans (comap_pre ..).ge
  · let _ := Fintype.ofFinite ι
    have := l _ _ ((perm_pre_le a g (σ ι ‹_› X) (Y ι ‹_› X)).trans' (congrArg _ (e ..)).ge)
    rw [copy] at this
    refine eq_of_le_of_rk_le (this.trans (eq_of_le_of_rk_le (perm_pre_le b g (σ ι ‹_› X) (f (Y ι ‹_› X))) ?_).ge) (by simp [r])
    rw [Emb.rk_eq, rk_pre _ (i ..), rk_pre, Emb.rk_eq]
    exact map_mul_eq_one (MulSemiringAction.toRingHom 𝔖 R g).mapMatrix (i ι ‹_› X)
  · have k {K : Lin} (a : R →+* Op K) (B) : pre a (1 : Matrix Unit Unit R) B = B := by ext u; simp [mem_pre, Unique.forall_iff]
    exact eq_of_le_of_rk_le ((l 1 B (k ..).ge).trans (k ..).le) (by simp [r, rank])
  · let q : Matrix Unit (Unit ⊕ Unit) R := .of fun _ => Sum.elim (fun _ => c) fun _ => -1
    have k {K : Lin} (a : R →+* Op K) : pre a q ⊥ = (a c).graph := by
      ext u; rw [mem_pre, mem_iff_rel, Op.rel_graph]; simp [q, act_apply, funext_iff, add_neg_eq_zero]
    have := l q ⊥ (k a.toRingHom).ge
    rw [show f ⊥ = ⊥ from rk_eq_zero.1 (by simp [rank]), k] at this
    exact eq_of_le_of_rk_le this (by simp [r])

theorem exists_point_of_idem (h : HasUnits R) (idem : ∀ B, ∃ e, e * e = e ∧ (a e).range = B) (rank : ∀ c, ‖b c‖ ≤ ‖a c‖) :
    ∃ x : Point K Ω, ∀ c, x (a c).graph = (b c).graph := by
  choose e i r using idem
  have j {K : Lin} [Tensor K] (a : R →ᵣ Op K) {e} (i : e * e = e) : a e * a e = a e := by rw [← map_mul, i]
  have le {p q} (hq : q * q = q) (c) (l : ∀ u, (fun _ => u) ∈ (a p).range → (fun _ => a c u) ∈ (a q).range) (u)
      (m : (fun _ => u) ∈ (b p).range) : (fun _ => b c u) ∈ (b q).range := by
    have : a (q * c * p - c * p) = 0 := Op.ext fun u => by
      simpa [sub_eq_zero] using (Op.mem_range_idem (j a hq)).1 (l (a p u) (by simp))
    have z : (b (q * c * p - c * p)).range = ⊥ := rk_eq_zero.1 <| (rk_nonneg _).antisymm' <| (rank _).trans (by simp [this, ← Op.rk_range])
    obtain ⟨w, rfl⟩ := Op.mem_range.1 m
    rw [Op.mem_range_idem (j b hq), ← sub_eq_zero]
    simpa using congrFun (z.le (x := fun _ => _) (Op.mem_range.2 ⟨w, rfl⟩)) ()
  have n (B) : rk (b (e B)).range = rk B := by
    have k {K : Lin} [Tensor K] (a : R →ᵣ Op K) : ‖a (1 - e B)‖ = 1 - ‖a (e B)‖ := by
      rw [map_sub, _root_.map_one, ← Op.rk_range, Op.range_one_sub (j a (i B)), Op.rk_ker]
    have := congrArg rk (r B)
    rw [Op.rk_range] at *
    linarith [k a, k b, rank (e B), rank (1 - e B)]
  refine (exists_point_of_unit a b h (fun B => (b (e B)).range) n (fun g B => eq_of_le_of_rk_le ?_ (by simp only [n, Emb.rk_eq, le_rfl]))
    fun c A B l => le (i B) c (by rwa [r, r])).imp fun _ => And.right
  intro u m
  rw [← Op.range_smul, ← map_smul]
  simpa only [_root_.map_one, Op.one_apply] using le (p := e (perm g B)) (q := g • e B) (by rw [← smul_mul', i]) 1
    (by simp only [map_smul, Op.range_smul, r]; simp) (u ()) m

end Grand.Pack
