import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.DefinedLetters
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds
open FormsAsCovers.Hall.Pad (PointEvaluationData)
open Words (Ops LetterIndexData)

variable {P V Φ ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} [OpField Φ] {D : V → P → ℝ} {A : Subring Φ} {u v w : V} {Y Z : Set Site} {δ θ : ℝ}

local notation "𝔽" => X.self.Fn

theorem tie_move_data_to_zone {s : 𝔽} {A B} (d : PointEvaluationData (ground X) Zᶜ δ s (sectionsOnSites X Z A) (sectionsOnSites X Z B)) (on : Lies (Y ∪ Z) s) (large : ¬Y.Countable) : letI := d.fintype; letI := d.points
    ∃ (e : d.κ → X.k) (x : d.ι → X.k) (g : d.ι → d.κ → X.k) (y : 𝔽), Lies Y e ∧ Lies (Y ∪ Z) x ∧ Lies (Y ∪ Z) g ∧ ‖y‖ ≤ δ ∧ 1 - δ ≤ ‖∑ i, d.α i * ground X (x i)‖ ∧
      (∀ k, ∑ i, (e k * d.a k i - d.b k i) * x i = 0) ∧ ∀ i, y ∣ s * d.α i - d.β i - ∑ k, (∑ l, (s * d.α l - d.β l) * ground X (g l k)) * ground X (e k * d.a k i - d.b k i) := by
  let := d.fintype; let := d.points
  obtain ⟨⟨g, y, small, row⟩, x, solves, big⟩ := And.intro (tie_of_row_equations d) d.large
  obtain ⟨R, sub, cR, l⟩ := Lies.exists_countable (show Lies (Y ∪ Z) (s, d.α, d.β, d.a, d.b) from lies_prod.2 ⟨on, Lies.mono (by
    simpa only [lies_prod, lies_pi, compl_compl] using And.intro (d.α_mem · |>.2) (And.intro (d.β_mem · |>.2) (And.intro d.lies_a d.lies_b))) (subset_union_right (t := Z))⟩)
  obtain ⟨U, cU, k⟩ := exists_lies (d.s₀, x, g)
  simp only [lies_prod] at k
  simp only [lies_prod, lies_pi] at l
  obtain ⟨γ, fix, into⟩ := Grand.Transport.exists_perm_into cR cU large
  have all : γ '' U ⊆ Y ∪ Z := image_subset_iff.2 fun t m => (em (t ∈ R)).elim (fun h => mem_of_eq_of_mem (s := Y ∪ Z) (fix t h) (sub h)) fun h => .inl (into ⟨t, ⟨m, h⟩, rfl⟩).1
  have copy (x) : ground X (γ • x) = γ • ground X x := map_smul (X.self.embed.comp (emb X.k X.F)) γ x
  have e₁ := l.1.fixed fix
  have e₂ (i) := (l.2.1 i).fixed fix
  have e₃ (i) := (l.2.2.1 i).fixed fix
  have e₄ (k i) := (l.2.2.2.1 k i).fixed fix
  have e₅ (k i) := (l.2.2.2.2 k i).fixed fix
  refine ⟨γ • d.s₀, γ • x, γ • g, γ • y, ((k.1.inter (lies_pi.2 d.lies_s)).image γ).mono (image_subset_iff.2 fun t m => (em (t ∈ R)).elim
    (fun h => mem_of_eq_of_mem (s := Y) (fix t h) ((sub h).resolve_right m.2)) fun h => (into ⟨t, ⟨m.1, h⟩, rfl⟩).1), (k.2.1.image γ).mono all, (k.2.2.image γ).mono all,
    by rwa [rank_smul], ?_, fun k => ?_, fun i => ?_⟩
  · simpa only [Finset.smul_sum, smul_mul', e₂, Pi.smul_apply, copy] using big.trans (rank_smul γ _).ge
  · simpa only [Finset.smul_sum, smul_mul', smul_sub, e₄, e₅, Pi.smul_apply, smul_zero] using congr(γ • $(solves k))
  · simpa only [MulSemiringAction.toRingHom_apply, Finset.smul_sum, smul_mul', smul_sub, e₁, e₂, e₃, e₄, e₅, Pi.smul_apply, ← copy] using
      map_dvd (MulSemiringAction.toRingHom 𝔖 𝔽 γ) (row i)

theorem ground_mem (c) : ground X c ∈ secs X 0 := mem_of_eq_of_mem (s := (secs X 0 : Set 𝔽)) (emb_mk₂ fun _ => c).symm (emb_mem_sections_zero _)

variable (X D A) in
structure Cross where
  act (u v : V) : 𝔽 →+ Φ
  mem {u v : V} {s : 𝔽} : s ∈ secs X (D v - D u) → act u v s ∈ A
  mul {u v w : V} {s t : 𝔽} : s ∈ secs X (D v - D u) → act v w t * act u v s = act u w (t * s)
  norm_le {u v : V} {s : 𝔽} : s ∈ secs X (D v - D u) → ‖act u v s‖ ≤ ‖s‖
  le_norm {u v : V} {s : 𝔽} : s ∈ secs X (D v - D u) → IsUnit s → ‖act u u 1‖ ≤ ‖act u v s‖

def Degrees.Frame.cross [Fintype V] [Fintype ι] {K : Type} [OpField K] [Consts K Φ] {Λ : Degrees K Φ} {t : ι → P → ℝ}
    (F : Λ.Frame fun p q : V × ι => secs X (D q.1 + t q.2 - (D p.1 + t p.2))) (one : ∑ p, ‖F.act p p 1‖ ≤ 1)
    (h : ∀ p q, ∀ s ∈ secs X (D q.1 + t q.2 - (D p.1 + t p.2)), ‖s‖ * ‖F.act p p 1‖ ≤ ‖F.act p q s‖ ∧ ‖F.act p q s‖ ≤ ‖s‖ * ‖F.act q q 1‖) : Cross X D F.ring :=
  have mem {u v s} (m : s ∈ secs X (D v - D u)) (r) : s ∈ secs X (D v + t r - (D u + t r)) := by rwa [add_sub_add_right_eq_sub]
  have mul {u v w s x} (f : ι → Φ) (m : s ∈ secs X (D v - D u)) : (∑ r, f r * F.act (v, r) (w, r) x) * ∑ r, F.act (u, r) (v, r) s = ∑ r, f r * F.act (u, r) (w, r) (x * s) :=
    (Finset.sum_mul_sum ..).trans <| Finset.sum_congr rfl fun r _ => by
      rw [Fintype.sum_eq_single r fun _ n => by simp [mul_assoc, F.orth, n.symm], mul_assoc, F.mul (u := (u, r)) (v := (v, r)) _ _ (mem m r)]
  { act u v := ∑ r, F.act (u, r) (v, r)
    mem m := by simpa using sum_mem fun r _ => F.mem (v := (_, r)) (w := (_, r)) (mem m r)
    mul m := by simpa using mul 1 m
    norm_le {u v s} m := by
      grw [AddMonoidHom.finsetSum_apply, norm_sum_le_of_le _ fun r _ => (h (u, r) (v, r) s (mem m r)).2, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (norm_nonneg _) ((Finset.single_le_sum (f := fun v => ∑ r, ‖F.act (v, r) (v, r) 1‖) (fun _ _ => by positivity) (Finset.mem_univ v)).trans
        (by rwa [Fintype.sum_prod_type] at one))
    le_norm {u v s} m unit := by
      choose f e using fun r => Line.exists_left_of_rank (a := F.act (u, r) (v, r) s) (e := F.act (u, r) (u, r) 1) (by rw [F.mul _ _ (one_mem_secs_of_nonneg (sub_self _).ge), mul_one])
        (by simpa [isUnit_iff_rank.1 unit] using (h (u, r) (v, r) s (mem m r)).1)
      simpa [mul f m, e] using rank_mul_le_right (∑ r, f r * F.act (v, r) (v, r) 1) (∑ r, F.act (u, r) (v, r) s) }

def Rows.IsTrue.cross [Fintype V] [Fintype ι] {B : Fibration X} {t : ι → P → ℝ} {F : Rows B fun p : V × ι => D p.1 + t p.2} {ρ} (h : F.IsTrue ρ) : Cross X D F.ring :=
  Degrees.Frame.cross (t := t) F (by simpa only [h.rank, ← Finset.sum_div] using div_self_le_one _) fun p q s m =>
    ⟨h.le_norm (v := p) (w := q) m, h.calm (u := p) (v := p) (w := q) (a := 0) (y := s) (Submodule.subset_span ⟨0, zero_mem _, s, m, by simp, Prod.ext (map_zero _) rfl⟩)⟩

namespace Cross

variable (ℓ : Cross X D A) {α : Type*} {l : Filter α} {𝒱 : α → Bound.Flat.Values} {J I E : Type} {W : ∀ i, Ops (J ⊕ I ⊕ E) (𝒱 i)} {m : α → ℝ}
  {ρ : ∀ i, Φ → Module.End (𝒱 i).R (W i).M}

variable (A l m) in
structure Generic (W : ∀ i, Ops (J ⊕ I ⊕ E) (𝒱 i)) (ρ : ∀ i, Φ → Module.End (𝒱 i).R (W i).M) : Prop where
  hom (i : α) : ∃ φ : A →+* Module.End (𝒱 i).R (W i).M, ∀ x, φ x = ρ i x
  rank {x : Φ} : x ∈ A → Tendsto (fun i => (W i).space.dim (ρ i x).range / m i) l (𝓝 ‖x‖)
  pos : ∀ᶠ i in l, 0 < m i

theorem eventually_small (h : Generic A l m W ρ) [Fintype ι] {f : ι → 𝔽} {y} (mem : ∀ k, f k ∈ secs X (D w - D u)) (dvd : ∀ k, y ∣ f k) (lt : ‖y‖ < θ) :
    ∀ᶠ i in l, (W i).space.dim (⨆ k, (ρ i (ℓ.act u w (f k))).range) ≤ θ * m i := by
  classical
  obtain ⟨T, c, on⟩ := exists_lies (y, f)
  obtain ⟨e, mul, sum, rank, off⟩ : ∃ e : Option ι → Option ι → X.self.C, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∑ i, e i i = 1 ∧ ∑ i, ‖e i i‖ = 1 ∧
      ∀ i j, Lies Tᶜ (e i j) := by
    obtain ⟨⟨e, mul, sum, rank⟩, J, off⟩ := And.intro (exists_matrix_units (R := X.self.C) (Option ι)) (exists_avoid c)
    exact ⟨(moveHom J <| e · ·), fun _ _ _ _ => by rw [← map_mul, mul, apply_ite (moveHom J), map_zero], by rw [← map_sum, sum, map_one],
      by simp [-moveHom_apply, rank, Nat.cast_add_one_ne_zero], fun _ _ => (lies_move J (Nominal.lies _)).mono (image_univ.le.trans off)⟩
  have const (i j) : emb X.self.C 𝔽 (e i j) ∈ secs X (D u - D u) := sub_self (D u) ▸ emb_mem_sections_zero _
  let g (j) := ∑ k, f k * emb X.self.C 𝔽 (e j k)
  have sec (j) : g j ∈ secs X (D w - D u) := sum_mem fun k _ => by simpa using mul_mem_sections₂ (mem k) (const j k)
  have small (j) : ‖g j‖ ≤ ‖y‖ * ‖e j j‖ := by
    rw [← (emb X.self.C 𝔽).rank_map, mul_comm, ← (Apart.symm (show y ⫫ emb X.self.C 𝔽 (e j j) from ⟨T, (lies_prod.1 on).1, lies_emb (off j j)⟩)).rank_mul]
    refine norm_le_of_dvd (Finset.dvd_sum fun k _ => ((mul_dvd_mul_left _ (dvd k)).mul_right (emb X.self.C 𝔽 (e j k))).trans (dvd_of_eq ?_))
    rw [← (commute_of_lies ((lies_prod.1 on).2.apply k) (lies_emb (off j j))).eq, mul_assoc, ← map_mul, mul]; simp
  filter_upwards [h.pos, (tendsto_finsetSum .univ fun j _ => h.rank (ℓ.mem (sec j))).eventually_le_const (u := θ)
    ((Finset.sum_le_sum fun j _ => (ℓ.norm_le (sec j)).trans (small j)).trans_lt (by rwa [← Finset.mul_sum, rank, mul_one]))] with i pos le
  rw [← Finset.sum_div, div_le_iff₀ pos] at le
  obtain ⟨φ, eq⟩ := h.hom i
  refine (((W i).space.dim_mono (iSup_le fun k => ?_)).trans (Finset.le_sum_of_subadditive _ (by simp) (fun U U' => ?_) _ _)).trans le
  · have : (⟨_, ℓ.mem (mem k)⟩ : A) = ∑ j, ⟨_, ℓ.mem (sec j)⟩ * ⟨_, ℓ.mem (const k j)⟩ := Subtype.ext <| by
      simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, ℓ.mul (const _ _), ← map_sum, g, Finset.sum_mul, mul_assoc, ← map_mul, mul]
      simp [apply_ite (emb X.self.C 𝔽), ← Finset.mul_sum, ← map_sum, sum, -map_sum, -Fintype.sum_option, ← map_sum (emb X.self.C 𝔽)]
    replace := congr(φ $this)
    simp only [map_sum, map_mul φ] at this
    simp only [eq] at this
    rintro _ ⟨x, rfl⟩
    rw [this, LinearMap.sum_apply]
    exact sum_mem fun j k => Finset.single_le_sum (f := fun j => (ρ i (ℓ.act u w (g j))).range) (fun _ _ => bot_le) k ⟨_, rfl⟩
  · exact (Bound.Flat.Mod.dim_sup ..).trans_le (sub_le_self _ (Bound.Flat.Mod.dim_nonneg ..))

theorem eventually_large (h : Generic A l m W ρ) {s} (mem : s ∈ secs X (D v - D u)) (le : D u ≤ D v) (lt : ‖ℓ.act v v 1‖ - ‖ℓ.act u u 1‖ + (1 - ‖s‖) < θ) :
    ∀ᶠ i in l, (W i).space.len - (W i).space.dim ((ρ i (ℓ.act u v s)).range ⊔ (ρ i (1 - ℓ.act v v 1)).range) ≤ θ * m i := by
  have one := one_mem_secs_of_nonneg (X := X) (sub_self (D v)).ge
  obtain ⟨t, k, near⟩ := exists_unit_sec mem (sub_nonneg.2 le)
  filter_upwards [h.pos, ((h.rank (one_mem _)).sub ((h.rank (ℓ.mem mem)).add (h.rank (sub_mem (one_mem _) (ℓ.mem one))))).eventually_le_const (u := θ) (by
    linarith [ℓ.le_norm k t.isUnit, (congrArg norm (map_sub (ℓ.act u v) t.1 s)).ge.trans (ℓ.norm_le (sub_mem k mem)), norm_sub_norm_le (ℓ.act u v t) (ℓ.act u v s), norm_sub_norm_le 1 (ℓ.act v v 1)])] with i pos le
  obtain ⟨φ, eq⟩ := h.hom i
  rw [← add_div, ← sub_div, div_le_iff₀ pos, show ρ i 1 = .id from (eq 1).symm.trans φ.map_one, LinearMap.range_id, Bound.Flat.Mod.dim_top] at le
  have mul {x y} (a : x ∈ A) (b : y ∈ A) (ξ) : ρ i x (ρ i y ξ) = ρ i (x * y) ξ := by simpa only [eq] using! LinearMap.congr_fun (φ.map_mul ⟨x, a⟩ ⟨y, b⟩).symm ξ
  rw [Bound.Flat.Mod.dim_sup, (Submodule.eq_bot_iff (_ ⊓ _)).2]
  · simpa using le
  rintro _ ⟨⟨a, rfl⟩, b, e⟩
  simpa [mul (ℓ.mem one) (ℓ.mem mem), mul (ℓ.mem one) (sub_mem (one_mem _) (ℓ.mem one)), mul_sub, ℓ.mul mem, ℓ.mul one, show ρ i 0 = 0 from (eq 0).symm.trans φ.map_zero]
    using congr(ρ i (ℓ.act v v 1) $e).symm

end Cross

theorem exists_letterIndexData {s : 𝔽} {F G} (t : PointEvaluationData (ground X) Zᶜ δ s (sectionsOnSites X Z F) (sectionsOnSites X Z G)) (on : Lies (Y ∪ Z) s) (large : ¬Y.Countable) : ∃ U ⊆ Y, U.Countable ∧
    ∀ {V Φ : Type} [OpField Φ] {D : V → P → ℝ} {A : Subring Φ} (ℓ : Cross X D A) {u v w θ} {α : Type*} {l : Filter α} {𝒱 : α → _} {J I E} {W : ∀ i, Ops (J ⊕ I ⊕ E) (𝒱 i)} {m ρ} (o e),
      Cross.Generic A l m W ρ → s ∈ secs X (D w - D v) → D u ≤ D v → F ≤ D v - D u → G ≤ D w - D u → ‖ℓ.act v v 1‖ - ‖ℓ.act u u 1‖ + δ < θ →
      (∀ i, (W i).op (.inr (.inl o)) = ρ i 1) → (∀ i, (W i).op (.inr (.inr e)) = ρ i (ℓ.act v w s)) →
      (∀ u v, ∀ s ∈ sectionsOnSites X Z (D v - D u), ∃ g, ∀ i, (W i).op (.inr (.inl g)) = ρ i (ℓ.act u v s)) →
      (∀ u v, ∀ s ∈ sectionsOnSites X (Y ∪ Z) (D v - D u), ∃ g, ∀ i, (W i).op (.inr (.inr g)) = ρ i (ℓ.act u v s)) →
      (∀ c, Lies U c → ∃ g, ∃ x ∈ A, x * ℓ.act u u 1 = ℓ.act u u (ground X c) ∧ ∀ i, (W i).op (.inl g) = ρ i x) →
        ∃ n : LetterIndexData J I E, n.s = e ∧ n.o = o ∧ ∀ᶠ i in l, n.Holds (W i) (θ * m i) := by
  let := t.fintype; let := t.points
  obtain ⟨c, x, g, y, lc, lx, lg, small, big, solves, row⟩ := tie_move_data_to_zone t on large
  obtain ⟨U, sub, cU, lc⟩ := lc.exists_countable
  refine ⟨U, sub, cU, ?_⟩
  intro V Φ _ D A ℓ u v w θ α l 𝒱 J I E W m ρ o e h ms le low high lt unit name own shared wild
  choose φ eq using h.hom
  let Γ : Subring (FreeRing (J ⊕ I ⊕ E) × Φ) := (⨅ i, ((W i).act.comp (.fst _ A)).eqLocus ((φ i).comp (.snd ..))).map ((RingHom.id _).prodMap A.subtype)
  have of {g x} (m : x ∈ A) (e : ∀ i, (W i).op g = ρ i x) : (.of g, x) ∈ Γ := ⟨(.of g, ⟨x, m⟩), by simpa [Ops.act, eq] using e, rfl⟩
  have act {p a x} (m : p ∈ Γ) (f : p.1 = a) (e : p.2 = x) (i) : (W i).act a = ρ i x := by
    obtain ⟨p, m, rfl⟩ := m; subst f e; exact (Subring.mem_iInf.1 m i).trans (eq i p.2)
  have zero (i) : ρ i 0 = 0 := (eq i 0).symm.trans (map_zero _)
  have const {T c} (l : Lies T c) : ground X c ∈ sectionsOnSites X T (D u - D u) := ⟨sub_self (D u) ▸ ground_mem c, X.self.embed.lies_iff.2 (lies_emb l)⟩
  have one (v) : 1 ∈ sectionsOnSites X Z (D v - D v) := ⟨one_mem_secs_of_nonneg (sub_self _).ge, .of_fixed smul_one⟩
  have mα (i) : t.α i ∈ sectionsOnSites X Z (D v - D u) := (t.α_mem i).imp_left (sections_mono₂ low ·)
  have mβ (i) : t.β i ∈ sectionsOnSites X Z (D w - D u) := (t.β_mem i).imp_left (sections_mono₂ high ·)
  have diff (i) : s * t.α i - t.β i ∈ secs X (D w - D u) := sub_mem (by simpa using mul_mem_sections₂ ms (mα i).1) (mβ i).1
  have times {F s} (m : s ∈ secs X F) (c) : s * ground X c ∈ secs X F := by simpa only [add_zero] using mul_mem_sections₂ m (ground_mem c)
  have my (k) : ∑ l, (s * t.α l - t.β l) * ground X (g l k) ∈ sectionsOnSites X (Y ∪ Z) (D w - D u) := ⟨sum_mem fun l _ => times (diff l) _, (lying 𝔽 _).sum_mem fun l _ =>
    mul_mem (sub_mem (mul_mem on ((mα l).2.mono subset_union_right)) ((mβ l).2.mono subset_union_right)) (const ((lg.apply l).apply k)).2⟩
  replace own {u v s} (m : s ∈ sectionsOnSites X Z (D v - D u)) := (own u v s m).imp fun _ => of (ℓ.mem m.1)
  replace shared {u v s} (m : s ∈ sectionsOnSites X (Y ∪ Z) (D v - D u)) := (shared u v s m).imp fun _ => of (ℓ.mem m.1)
  obtain ⟨nv, ev⟩ := own (one v)
  choose nα eα using fun i => own (mα i)
  choose nβ eβ using fun i => own (mβ i)
  choose na ea using fun k i => own (const ((t.lies_a k i).mono (compl_compl Z).le))
  choose nb eb using fun k i => own (const ((t.lies_b k i).mono (compl_compl Z).le))
  choose nx ex using fun i => shared (const (lx.apply i))
  choose ny ey using fun k => shared (my k)
  choose nw z mz ez ew using fun k => wild _ (lc.apply k)
  have mul (v r c) := ℓ.mul (u := u) (v := u) (w := v) (t := r) (const (Nominal.lies c)).1
  replace ez (k i) : z k * ℓ.act u u (ground X (t.a k i)) - ℓ.act u u (ground X (t.b k i)) = ℓ.act u u (ground X (c k * t.a k i - t.b k i)) := by
    rw [map_sub, map_sub, map_mul, ← mul, ← ez, mul_assoc, mul, one_mul]
  have ec (k i) := sub_mem (mul_mem (of (mz k) (ew k)) (ea k i)) (eb k i)
  replace unit := of (one_mem _) unit
  replace name := of (ℓ.mem ms) name
  refine ⟨⟨e, o, nv, nα, nβ, na, nb, nw, nx, ny⟩, rfl, rfl, ?_⟩
  have grows := (ℓ.le_norm (one_mem_secs_of_nonneg (sub_nonneg.2 le)) isUnit_one).trans ((one_mul (1 : 𝔽) ▸ ℓ.mul (w := v) (t := 1) (one_mem_secs_of_nonneg (sub_nonneg.2 le))) ▸ rank_mul_le_left (ℓ.act v v 1) (ℓ.act u v 1))
  filter_upwards [ℓ.eventually_small (θ := θ) h (fun i => sub_mem (diff i) (sum_mem fun k _ => times (my k).1 _)) row (by linarith),
    ℓ.eventually_large (θ := θ) h (sum_mem (t := .univ) fun i _ => times (mα i).1 (x i)) le (by linarith)] with i small large
  refine ⟨(act (sub_mem unit (one_mem _)) rfl (sub_self 1) i).trans (zero i), (act (mul_mem name (sub_mem (one_mem _) ev)) rfl (by simp [mul_sub, ℓ.mul (one v).1]) i).trans (zero i),
    fun k => (act (sum_mem (t := .univ) fun j _ => mul_mem (ec k j) (ex j)) Prod.fst_sum ?_ i).trans (zero i), le_of_eq_of_le (congrArg _ (iSup_congr fun j => congrArg _ ?_)) small,
    le_of_eq_of_le (congrArg₂ (fun a b : Module.End _ (W i).M => _ - (W i).space.dim (a.range ⊔ b.range)) ?_ (act (sub_mem (one_mem _) ev) rfl rfl i)) large⟩
  · simp only [Prod.snd_sum, Prod.snd_mul, Prod.snd_sub, ez, mul, ← map_mul, ← map_sum, solves, map_zero]
  · exact act (sub_mem (sub_mem (mul_mem name (eα j)) (mul_mem unit (eβ j))) (sum_mem (t := .univ) fun k _ => mul_mem (ey k) (ec k j)))
      (by rw [Prod.fst_sub, Prod.fst_sum]; rfl) (by simp only [Prod.snd_sum, Prod.snd_mul, Prod.snd_sub, ez, mul, ℓ.mul (mα j).1, one_mul, map_sub (ℓ.act u w)]; rw [map_sum]) i
  · exact act (sum_mem (t := .univ) fun j _ => mul_mem (eα j) (ex j)) Prod.fst_sum (by simp only [Prod.snd_sum, Prod.snd_mul, mul, map_sum]) i

theorem generic_of_deep {α : Type*} {l : Filter α} {K J I E : Type} [OpField K] [Consts K Φ] [Serves K Φ] {Λ : Degrees K Φ} {L : α → Words.Lat Λ} {𝓐} (h : Words.Lat.IsDeep l L 𝓐)
    (mem : A ∈ 𝓐) (t : Λ.IsTame A) {μ : ℝ} (pos : 0 < μ) (large : ∀ᶠ i in l, μ ≤ (L i).base.space.len) (ω : ∀ i, J ⊕ I ⊕ E → _) :
    Cross.Generic A l (L · |>.base.space.len) (fun i => ⟨((L i).pair t).space, ω i⟩) fun i x => ((L i).pair t).act ((L i).φ x) := by
  have keeps (i) (x : A) : (L i).φ x ∈ ((L i).pair t).ring := ⟨fun _ => mem_word x.2, fun _ => mem_word x.2⟩
  refine ⟨fun i => ⟨.mk' ⟨⟨fun x : A => ((L i).pair t).act ((L i).φ x), by simp⟩, fun x y => by simpa using Words.Pair.act_mul (keeps i x) (keeps i y)⟩
    fun x y => by simpa using Words.Pair.act_add (keeps i x) (keeps i y), fun _ => rfl⟩, fun {x} m => Metric.tendsto_nhds.2 fun ε z => ?_, large.mono fun _ => pos.trans_le⟩
  filter_upwards [large, Line.eventually_generic t h mem m (half_pos (mul_pos z pos))] with i large near
  have p := pos.trans_le large
  rw [Real.dist_eq, div_sub' p.ne', abs_div, abs_of_pos p, div_lt_iff₀ p, mul_comm]
  refine lt_of_le_of_lt (le_of_eq_of_le ?_ near) ((half_lt_self (mul_pos z pos)).trans_le (by gcongr))
  rw [Words.Pair.len_eq]
  rw [(Line.sends_pair t (L i) m).rank_eq, ← Words.Pair.dim_image _ (Submodule.map_le_iff_le_comap.2 (keeps i ⟨x, m⟩).1)]
  refine congrArg (fun U => |((L i).pair t).space.dim U - _|) (le_antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := Words.Pair.cls_surjective _ v
    exact ⟨_, ⟨v, v.2, rfl⟩, (Words.Pair.act_cls (keeps i ⟨x, m⟩) v).symm⟩
  · rintro _ ⟨_, ⟨v, k, e⟩, rfl⟩
    exact ⟨_, (Words.Pair.act_cls (keeps i ⟨x, m⟩) ⟨v, k⟩).trans (congrArg _ (Subtype.ext e))⟩

end FormsAsCovers.Summit.Far
