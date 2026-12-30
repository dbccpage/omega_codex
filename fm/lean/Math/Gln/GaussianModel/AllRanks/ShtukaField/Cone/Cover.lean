import Gln.GaussianModel.AllRanks.ShtukaField.FlowAtFarPoint

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Far Finset
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n m : ℕ} {ι : Type} [Finite ι] {Z : L.Sub ι}

theorem Tangent.exists_bump (g : GL (Fin n) 𝔸) (s : Fin n → ℚ) : ∃ ψ : ContinuousProfile n, ∀ t, ψ (address g t) = if t = s then 1 else 0 := by
  obtain ⟨χ, one, -⟩ := exists_cutoff (isCompact_singleton (x := address g s))
  obtain ⟨θ, z, o, -⟩ := exists_continuous_zero_one_of_isCompact (((vectors g χ).erase s).finite_toSet.image (address g)).isCompact
    (isClosed_singleton (x := address g s)) (by simp [address_apply, (Matrix.mulVec_injective_of_isUnit g.isUnit).eq_iff, rat_injective.eq_iff])
  refine ⟨⟨⟨θ * χ, θ.continuous.mul (map_continuous χ)⟩, χ.hasCompactSupport.mul_left⟩, fun t => ?_⟩
  change θ _ * χ _ = _
  obtain rfl | ne := eq_or_ne t s
  · simp [one, o (Set.mem_singleton _)]
  rw [ite_eq_right ne, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => z ⟨t, mem_erase.2 ⟨ne, mem_vectors.2 h⟩, rfl⟩

namespace FarPoint
variable (x : FarPoint n) (y : FarPoint m)

def sites : Submodule ℚ Qbar := .span ℚ (.range x.α)

theorem mem_sites {c} : c ∈ x.sites ↔ ∃ t, x.site t = c := by simp only [sites, Submodule.mem_span_range_iff_exists_fun, site, Rat.smul_def]

theorem exists_frame_eq (g : GL (Fin n) 𝔸) {w : ℝ} (p : 0 < w) {α : Type} (v : ℝ) (S : Finset α) (f : α → Fin n → ℚ) (ψ : α → ℝ) :
    ∃ l, ∀ (β) {Q : Width τ} [Q.Linear] (𝒜 : Acts Q Adm L), frame ⟨g, β⟩ 𝒜 w l = 𝒜.model v S (site ⟨g, β⟩ <| f ·) ψ := by
  choose b val using Tangent.exists_bump g
  have key (t) : (∑ a ∈ S, (max (ψ a) 0 * (w * density g)) • b (f a)) (address g t) = (∑ a ∈ S with f a = t, max (ψ a) 0) * (w * density g) := by
    simp [val, sum_filter, sum_mul, eq_comm]
  refine ⟨(∑ a ∈ S, (max (ψ a) 0 * (w * density g)) • b (f a), v * w), fun β _ _ 𝒜 => ?_⟩
  rw [frame_eq _ _ (S := S.image f), ← 𝒜.model_max (S := S), ← 𝒜.model_merge (S := S.image f) (by simp) (fun _ => mem_image_of_mem f) fun _ _ => le_sup_right]
  · simp only [key, mul_div_cancel_right₀ _ p.ne', mul_div_cancel_right₀ _ (mul_pos p (density_pos g)).ne']
  · intro t z
    obtain ⟨a, k, -⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul (key t ▸ z))
    exact mem_image.2 ⟨a, mem_filter.1 k⟩

theorem exists_relabel_map (g : GL (Fin n) 𝔸) (g' : GL (Fin m) 𝔸) (φ : (Fin n → ℚ) → Fin m → ℚ) : ∃ (f : Pos → Pos) (h : Pos → Cond n → Cond m),
    ∀ α β, (∀ t, site ⟨g', β⟩ (φ t) = site ⟨g, α⟩ t) → ∀ ξ, (model W ⟨g, α⟩).scale ξ = fun w l => (model W ⟨g', β⟩).scale ξ (f w) (h w l) := by
  have p (w : Pos) : 0 < w * density g / density g' := div_pos (mul_pos w.2 (density_pos g)) (density_pos g')
  choose h e using fun (w : Pos) (l : Cond n) => exists_frame_eq (τ := τ) (L := L) g' (p w) (l.2 / w) (vectors g l.1) φ fun t => l.1 (address g t) / (w * density g)
  refine ⟨fun w => ⟨_, p w⟩, h, fun α β s ξ => funext₂ fun w l => ?_⟩
  rw [model_scale, model_scale, e, funext s]; dsimp only; rw [div_mul_cancel₀ _ (density_pos g').ne']; rfl

variable {x y}

theorem exists_relabel (sub : x.sites ≤ y.sites) :
    ∃ (f : Pos → Pos) (h : Pos → Cond n → Cond m), ∀ ξ, (x.model W).scale ξ = fun w l => (y.model W).scale ξ (f w) (h w l) := by
  choose φ e using fun t => y.mem_sites.1 (sub (x.mem_sites.2 ⟨t, rfl⟩))
  exact (exists_relabel_map W x.g y.g φ).imp fun _ => .imp fun _ h => h x.α y.α e

theorem invariants_mono (sub : x.sites ≤ y.sites) : invariants (constants L).incl (x.model W) ≤ invariants (constants L).incl (y.model W) := by
  obtain ⟨f, h, e⟩ := exists_relabel W sub
  have := e 0
  simp only [FarModel.scale_zero] at this
  rw [this]; exact invariants_relabel_le f h

theorem gap_frob_of_invariant [Arith L] (h : invariants (constants L).incl (y.model (matrices L)) Z) (x : FarPoint n) (e : FarFormula L n ι) (ξ : ℝ) :
    e.gap (constants L).incl ((x.model (matrices L)).scale ξ) (frob L ξ Z) = e.gap (constants L).incl (x.model (matrices L)) Z := by
  let z : FarPoint (n + m) := ⟨1, Fin.append x.α y.α⟩
  obtain ⟨f, k, eq⟩ := exists_relabel (matrices L) (x := x) (y := z) (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨_, Fin.append_left _ _ i⟩))
  have := eq 0
  simp only [FarModel.scale_zero] at this
  rw [eq, this]
  exact gap_frob (x := z) (invariants_mono _ (x := y) (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨_, Fin.append_right _ _ i⟩)) h) (e.relabel f k) ξ

end FarPoint

variable {F : Type} [Field F] [NumberField F] (i : F →+* Qbar)

def FarPoint.ofField : FarPoint (Module.finrank ℚ F) := ⟨1, fun a => i (Module.finBasis ℚ F a)⟩

@[simp] theorem FarPoint.mem_sites_ofField {c} : c ∈ (ofField i).sites ↔ ∃ a, i a = c := by
  simp [mem_sites, (Module.finBasis ℚ F).equivFun.symm.surjective.exists, site, ofField, Rat.smul_def]

variable (L) [Arith L]

def coverField : SubField L := invariants (constants L).incl ((FarPoint.ofField i).model (matrices L))

theorem coverField_le_closure : coverField L i ≤ intClosure L := fun _ _ _ => FarPoint.intClosure_invariant

variable {L i}

theorem FarPoint.invariants_le_coverField (x : FarPoint n) (r : ∀ a, ∃ c, i c = x.α a) : invariants (constants L).incl (x.model (matrices L)) ≤ coverField L i :=
  invariants_mono _ (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => (mem_sites_ofField i).2 (r a)))

theorem coverField_frob (h : coverField L i Z) (ξ) : coverField L i (frob L ξ Z) := by
  rw [(FarPoint.intClosure_and_frob h).2]
  exact invariants_relabel_le (Pos.exp ξ * ·) (fun _ l => Real.exp ξ • l) (((FarPoint.ofField i).sameCounts_scale _ ξ).emb_mem h)

theorem coverField_const (C : (Const L).Sub ι) : coverField L i ((constants L).incl C) := invariants_const _ _ C

variable (L n) [HasField n]

def legField : SubField L := coverField L (embeddingInAlgebraicClosure₂ n)

theorem legField_le_closure : legField L n ≤ intClosure L := coverField_le_closure L _

variable {L n}

theorem FarPoint.legField_invariant {x : FarPoint m} (h : invariants (constants L).incl (x.model (matrices L)) Z) (r : ∀ a, ∃ c, embeddingInAlgebraicClosure₂ n c = x.α a) : legField L n Z :=
  x.invariants_le_coverField r h

theorem legField_frob (h : legField L n Z) (ξ) : legField L n (frob L ξ Z) := coverField_frob h ξ

theorem legField_const (C : (Const L).Sub ι) : legField L n ((constants L).incl C) := coverField_const C

end Grand
