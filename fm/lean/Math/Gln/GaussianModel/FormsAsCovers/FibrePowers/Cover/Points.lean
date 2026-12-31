import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Square
import Gln.GaussianModel.AllRanks.ShtukaField.Legs
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace FormsAsCovers.Powers.CoverField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Cover
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Laurent (Op Products)
open Grand.Far (Const)
open Grand.Volume (Exact)
open Grand.Variety (HasPoints)
variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] (F : CoverField L) (𝒰 : Ultrafilter ℕ)

variable (L) in
@[simps] def closure : CoverField L := ⟨intClosure L, intField_le_closure L, le_rfl, fun t _ => (closedFlow L).mem t⟩

theorem exists_points : ∃ (I : Type) (𝒱 : Ultrafilter I) (σ : SitedFieldEmbedding F.lin (FieldUltrapower 𝒱 (Const L))),
    ∀ {ι : Type} [Finite ι] (C : (Const L).Sub ι), σ (F.const C) = udiag 𝒱 _ C := by
  classical
  have := (stay L).neBot_copies (keeps_stay L) ((constantModelUltralimit L).hasSwaps fun _ => Integers.Large.swaps)
  have all (s : Finset (Σ n, F.lin.Sub (Fin n))) : ∀ᶠ c : Copy (ConstantUltralimit L) L in (stay L).copies, ∀ X ∈ s,
      c.dom (F.frozen X.2) ∧ c (stay L (F.incl X.2)) = F.incl X.2 := s.eventually_all.2 fun _ _ => ((stay L).eventually_dom _).and ((stay L).eventually_fix _)
  choose c h using fun s => (all s).exists
  obtain ⟨𝒱, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (Σ n, F.lin.Sub (Fin n))))
  have same {ι : Type} [Finite ι] (C : (Const L).Sub ι) : F.frozen (F.const C) = stay L (F.incl (F.const C)) :=
    (constantModelUltralimit L).toUProd.isometry.injective (by simpa using (constantModelUltralimit L).to_iff.1 (F.to_frozen (F.const C)))
  have back {K : Lin} {ι : Type} [Finite ι] (X : K.Sub ι) : ∃ (n : ℕ) (Y : K.Sub (Fin n)) (f : Mat (Fin n) ι), Y.map f = X := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    exact ⟨n, X.comap (.pull e), .pull e, le_antisymm (by simp [Lin.Sub.map_le_iff]) fun x m => Lin.Sub.mem_map.2 ⟨x ∘ e.symm, by simpa [Function.comp_def] using m, by simp [Function.comp_def]⟩⟩
  have late {n} (X : F.lin.Sub (Fin n)) := ((eventually_ge_atTop {⟨n, X⟩}).filter_mono le).mono fun s l => h s ⟨n, X⟩ (l (Finset.mem_singleton_self _))
  have dom {ι : Type} [Finite ι] (X : F.lin.Sub ι) : ∀ᶠ s in 𝒱, (c s).dom (F.frozen X) := by
    obtain ⟨n, Y, f, rfl⟩ := back X
    exact (late Y).mono fun s h => by rw [Hom.map_map]; exact (c s).dom.map h.1
  let G (s) : SubField F.lin := .preimage F.frozen ⟨(c s).dom, (c s).closed, (c s).dom_perm⟩
  let τ (s) : PartialFieldEmb (G s) L := PartialFieldEmb.comp (⟨(c s).emb, (c s).map_perm⟩ : PartialFieldEmb ⟨(c s).dom, (c s).closed, (c s).dom_perm⟩ L) (F.frozen.toPartialFieldEmb (G s)) fun _ _ _ h => h
  let p {ι : Type} [Finite ι] (X : F.lin.Sub ι) (s) : L.Sub ι := if G s X then τ s X else ⊤
  have lim {ι : Type} [Finite ι] (X : F.lin.Sub ι) : HasLim (p X) := by
    obtain ⟨S, count, o⟩ := exists_on X
    exact .of_on count fun s => by simp only [p]; split_ifs with m; exacts [(τ s).on m o, Class.top _]
  have eq {ι : Type} [Finite ι] (X : F.lin.Sub ι) : ∀ᶠ s in 𝒱, G s X ∧ p X s = τ s X := (dom X).mono fun s m => ⟨m, ite_eq_left m⟩
  clear_value p
  let σ : SitedFieldEmbedding F.lin (FieldUltrapower 𝒱 L) := ⟨⟨.mk' (fun X => ulim 𝒱 (p X))
    (fun X Y => (ultralimit_congr₄ (by filter_upwards [eq X, eq Y, eq (X ⊓ Y)] with s a b e; rw [a.2, b.2, e.2, (τ s).map_inf a.1 b.1])).trans (ultralimit_inf (p X) (p Y)))
    (fun f X => (ultralimit_congr₄ (by filter_upwards [eq X, eq (X.map f)] with s a e; rw [a.2, e.2, (τ s).map_map f a.1])).trans (ultralimit_map₂ (p X) f))
    (fun f X => (ultralimit_congr₄ (by filter_upwards [eq X, eq (X.comap f)] with s a e; rw [a.2, e.2, (τ s).map_comap f a.1])).trans (ultralimit_comap (p X) f)),
    fun X => rk_ultralimit_eq (X := p X) (tendsto_const_nhds.congr' ((eq X).mono fun s a => by simp only [a.2, (τ s).rk_eq a.1]))⟩,
    fun g X => (ultralimit_congr₄ (by filter_upwards [eq X, eq (perm g X)] with s a e; rw [a.2, e.2, (τ s).map_perm g a.1])).trans (ultralimit_perm (p X) g)⟩
  obtain ⟨i, e⟩ := ((constants L).incl.upow 𝒱).exists_lift σ fun _ _ X => by
    rw [SitedFieldEmbedding.range_uprod]
    exact SubField.uprod_ultralimit (X := p X) ((eq X).mono fun s a => by rw [a.2, SubField.range_incl]; exact (c s).neutral a.1 (F.neutral_frozen X))
  refine ⟨_, 𝒱, i, fun C => ?_⟩
  obtain ⟨n, C, f, rfl⟩ := back C
  simp only [Hom.map_map]
  refine congrArg _ (((constants L).incl.upow 𝒱).isometry.injective ((e _).trans ?_))
  rw [SitedFieldEmbedding.uprod_udiag]
  refine ultralimit_congr₄ (X := p (F.const C)) ?_
  filter_upwards [eq (F.const C), late (F.const C)] with s a b using a.2.trans ((congrArg (c s ·) (same C)).trans (b.2.trans (F.incl_const C)))

variable {𝒰} in
theorem hasPoints_of_emb (j : SitedFieldEmbedding (Const L) Ω) [Products Ω] [Exact j.range] (σ : SitedFieldEmbedding Ω (FieldUltrapower 𝒰 F.lin))
    (c : ∀ C : (Const L).Sub (Unit ⊕ Unit), σ (j C) = udiag 𝒰 _ (F.const C)) : HasPoints (Op j.range.lin) (Op Ω) := by
  obtain ⟨I, 𝒱, τ, h⟩ := F.exists_points
  let e := j.codRestrict j.range fun _ _ => j.range_self
  refine Variety.hasPoints_of_emb ((FieldUltraproduct.flatten 𝒰 (fun _ => 𝒱) fun _ _ => j.range.lin).comp ((((e.upow 𝒱).comp τ).upow 𝒰).comp σ)) fun C => ?_
  obtain ⟨A, -, a⟩ := j.range.incl_mem C
  obtain rfl : e A = C := j.range.incl.isometry.injective ((SitedFieldEmbedding.incl_codRestrict ..).trans a)
  simp only [SitedFieldEmbedding.comp_apply, ← a, c, SitedFieldEmbedding.uprod_udiag, h]
  exact (FieldUltraproduct.flatten_ultralimit fun _ _ => e A).trans (ulim_const_eq_ultrapowerDiagonal _)

def powConst : SitedFieldEmbedding (Const L) (FieldUltrapower 𝒰 F.lin) := (udiag 𝒰 F.lin).comp F.const
abbrev powConsts : SubField (FieldUltrapower 𝒰 F.lin) := (F.powConst 𝒰).range

@[simps] def powScaling : Scaling (F.powConsts 𝒰) where
  emb t := (F.flow t.log).upow 𝒰
  emb_one X := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp
  emb_mul p q X := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp [Real.log_mul p.ne' q.ne']
  emb_const := by rintro _ _ t _ ⟨C, -, rfl⟩; simp [powConst]

instance : Exact (F.powConsts 𝒰) := exact_range _ (F.incl.upow 𝒰) (by simp [powConst])
instance : Products (FieldUltrapower 𝒰 F.lin) := Exact.products (F.powConsts 𝒰)
instance : HasPoints (Op F.consts.lin) (Op F.lin) := F.hasPoints_of_emb _ (udiag (hyperfilter ℕ) _) fun _ => rfl
instance : HasPoints (Op F.sqConsts.lin) (Op F.Sq) := F.hasPoints_of_emb _ F.slices fun _ => F.slices_leg₁ _
instance : HasPoints (Op (F.powConsts 𝒰).lin) (Op (FieldUltrapower 𝒰 F.lin)) := F.hasPoints_of_emb _ (.id _) fun _ => rfl

section
variable {F 𝒰} {G : CoverField L} (le : F.field ≤ G.field) {ξ : ℕ → ℝ} (far : Tendsto ξ 𝒰 (cocompact ℝ))

@[simp] theorem inclusion_flow (t) (X : F.lin.Sub ι) : SubField.inclusion le (F.flow t X) = G.flow t (SubField.inclusion le X) := G.incl.isometry.injective (by simp)
@[simp] theorem inclusion_const (C : (Const L).Sub ι) : SubField.inclusion le (F.const C) = G.const C := G.incl.isometry.injective (by simp)

def toPow : SitedFieldEmbedding F.Sq (FieldUltrapower 𝒰 G.lin) := ((SubField.inclusion le).upow 𝒰).comp (F.isFree_ulim_flow far).lift

@[simp] theorem toPow_leg₁ (X : F.lin.Sub ι) : toPow le far (F.leg₁ X) = udiag 𝒰 _ (SubField.inclusion le X) := by simp [toPow]

@[simp] theorem toPow_leg₂ (X : F.lin.Sub ι) : toPow le far (F.leg₂ X) = ulim 𝒰 fun i => G.flow (ξ i) (SubField.inclusion le X) := by
  have := HasLim.fEmb (X := fun _ : ℕ => X) fun i => F.flow (ξ i)
  simp [toPow]

theorem toPow_const (C : (Const L).Sub ι) : toPow le far (F.sqConst C) = G.powConst 𝒰 C := by rw [← leg₁_const, toPow_leg₁, inclusion_const]; rfl

theorem toPow_flow (t) (A : F.Sq.Sub ι) : toPow le far (F.sqScaling.emb t A) = (G.powScaling 𝒰).emb t (toPow le far A) :=
  ext_legs ((toPow le far).comp (F.sqScaling.emb t)) (((G.powScaling 𝒰).emb t).comp (toPow le far)) (by simp) (fun _ _ X => by
    have := HasLim.fEmb (X := fun _ : ℕ => SubField.inclusion le X) fun i => G.flow (ξ i)
    simp [add_comm]) A

variable {n : ℕ} [HasField n] [NeZero n] (x : GenericPoint (matrices L) n)

theorem _root_.FormsAsCovers.Powers.Cover.tendsto_density : Tendsto (fun i => (Far.density (x.pt i).g).log) x.𝒰 (cocompact ℝ) :=
  (Real.tendsto_log_atTop.comp (Far.tendsto_density.comp ((Far.tendsto_lattice (matrices L)).comp x.tendsto))).mono_right atTop_le_cocompact

theorem toPow_legs {X : F.lin.Sub ι} (m : legField L n (F.incl X)) :
    G.incl.upow x.𝒰 (toPow le (Cover.tendsto_density x) (F.leg₁ X)) = x.emb (Sht.leg₁ L n (F.incl X)) ∧
    G.incl.upow x.𝒰 (toPow le (Cover.tendsto_density x) (F.leg₂ X)) = x.emb (Sht.leg₂ L n (F.incl X)) := by
  have := HasLim.fEmb (X := fun _ : ℕ => SubField.inclusion le X) fun i => G.flow (Far.density (x.pt i).g).log
  rw [Sht.emb_leg₁ m, Sht.emb_leg₂ m]; simp

end
end FormsAsCovers.Powers.CoverField
