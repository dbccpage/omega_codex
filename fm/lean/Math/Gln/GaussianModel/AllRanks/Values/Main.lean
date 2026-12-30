import Gln.GaussianModel.AllRanks.Values.CommonBase
import Gln.GaussianModel.AllRanks.Units.Main
import Gln.GaussianModel.AllRanks.Values.FixedChain
import Gln.GaussianModel.AllRanks.ModeratePlaces.Comap
import Gln.GaussianModel.AllRanks.ModeratePlaces.ShtukaField

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory 𝔸

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem disc_shrink {s : Sight n (Sht (matrices L) n)} (far : s.IsFar) (q : ℚˣ) (σ : Exponent n) : disc (s.ρ (Chain.shrink q σ.val)) (s.ρ σ) = 0 := by
  convert far.disc_mult (Units.map (algebraMap ℚ (Fld n)).toMonoidHom q⁻¹) σ using 3
  refine Test.ext fun x => ?_
  rw [Chain.shrink_apply q.ne_zero, multGL_rat]
  refine congrArg σ.val ?_
  rw [← map_inv, ← map_inv, inv_inv]; ext1; simp [Algebra.smul_def]

theorem ae_chain {β J : Type} [Finite β] [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {s : β → FarHeightComposite L n} {H}
    (e : H = fun b => (s b).height) (S : ModeratePlaces H 𝒰) {u : Exponent n → J → InvertibleMatrixClass (Sht (matrices L) n)} (a : ∀ b σ, (s b).Agrees 𝒰 (u σ) σ)
    {t : Set (Exponent n)} (count : t.Countable) : ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ ∀ σ ∈ t, c.val σ = S.order (u σ) x := by
  subst e
  obtain ⟨Z⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨h, far, rfl⟩ : ∃ (h : β → Lens Z.flow) (far : ∀ b, (Z.sight (h b)).IsFar), s = fun b => ⟨_, far b⟩ := by
    choose h e using fun b => Z.exists_lens (s b).isFar
    exact ⟨h, fun b => e b ▸ (s b).isFar, by simp only [e]⟩
  obtain ⟨l, fresh, ne, base⟩ := Z.exists_base
  choose c base using fun b => base (h b)
  obtain ⟨σ, down⟩ : ∃ σ : PartialFieldEmb Z.var.const (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), σ (Z.ext.emb X) = X := by
    rw [Z.isOver.const_eq]; exact ⟨Z.ext.emb.invOn, by simp⟩
  let T : Place.Transfer (fun b => (h b).toHeight) fun b => FarHeightComposite.height ⟨_, far b⟩ :=
    ⟨σ, Z.flow.le_const, Z.flow.rich.packings, (swaps_baseConstants Z.flow.rich.swaps).mono le_rfl Z.flow.le_old, by rintro _ _ _ ⟨X, m, rfl⟩; rwa [down],
      fun m z => by obtain ⟨X, rfl⟩ := Z.onto m; rwa [down]⟩
  have map {K : Lin} [Tensor K] (ρ : PartialFieldEmb Z.var.const K) (j : SitedFieldEmbedding _ K) (e : ∀ X : Lin.Sub _ (Unit ⊕ Unit), ρ (Z.ext.emb X) = j X) (X) :
      (InvertibleMatrixClass.emb Z.ext.emb X).Over Z.var.const ∧ (InvertibleMatrixClass.emb Z.ext.emb X).map ρ = InvertibleMatrixClass.emb j X := by
    obtain ⟨x, rfl⟩ : ∃ x, matrixClass x = X := ⟨X.rep, by simp⟩
    have m : Z.var.const (Auto.hom Z.ext.emb.toHom x).1.graph := by rw [Auto.graph_hom]; exact Z.isOver.const _
    rw [InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.map_matrixClass _ m]
    exact ⟨InvertibleMatrixClass.over_matrixClass_iff.2 m, congrArg _ (Units.ext (Lin.Map.graph_injective (by rw [Auto.graph_map _ m, Auto.graph_hom, Auto.graph_hom, e])))⟩
  replace up (b) := map (h b).rationalConstantsEmbedding (Z.sight (h b)).emb fun _ => rfl
  replace down := map σ (.id _) down
  have units : AreUnits (fun b => (h b).toHeight) (fun b => (h b).ρ) 𝒰 fun σ j => InvertibleMatrixClass.emb Z.ext.emb (u σ j) :=
    ⟨fun _ _ => (down _).1, fun b σ => (a b σ).congr fun j => congrArg (disc · _) (up b _).2.symm⟩
  have inv (a σ) := (S.comap T).order_congr (units.scalarlike σ) (units.mem (multGL n a • σ)) fun b => units.agree (units.mem _) (units.tendsto b (multGL n a • σ))
    fun j => (disc_triangle _ ((h b).ρ (multGL n a • σ).val) _).trans (add_le_of_nonpos_right ((far b).disc_mult a σ).le)
  filter_upwards [ae_isFixed (Rational.ae_chain ⟨Z.full, Z.pointed, fun p _ => Z.frame_log p, ne, fresh⟩ base (fun b _ _ _ _ k z p q e c _ => Z.powers (far b) k z p q e c) units (S.comap T)
    (fun b => disc_shrink (far b) (.mk0 2 two_ne_zero))) inv count, (ae_ball_iff count).2 fun σ _ => S.order_comap T (units.scalarlike σ)] with x ⟨c, fixed, e⟩ o
  exact ⟨c, fixed, fun σ m => by simp only [e σ m, o σ m, T, (down _).2, InvertibleMatrixClass.emb_id]⟩

theorem hasChains (𝓖 : Setting L n) : Place.HasChains 𝓖 := fun S _ count => by
  choose s m e using fun j => (FarHeightComposite.forall_heights (P := fun h => ∃ s ∈ 𝓖.sights, h = s.height)).2 (fun s m => ⟨s, m, rfl⟩) _
    ((FarHeightComposite.heights 𝓖.sights).equivFin.symm j).2
  exact ae_chain (funext e) S (fun b σ => ((𝓖.tracks σ).gap (m b)).mono_left Nat.hyperfilter_le_atTop) count

end Grand.Value
