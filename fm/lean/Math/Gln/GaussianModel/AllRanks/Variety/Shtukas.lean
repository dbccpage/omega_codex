import Gln.GaussianModel.AllRanks.Variety.Cover.Units
import Gln.GaussianModel.AllRanks.Variety.DensePoints
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Main
import Gln.GaussianModel.AllRanks.Growth.DensePoints
import Gln.GaussianModel.AllRanks.Code.Hard
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.FiniteExtension

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Lower FarHeightComposite
open GaussianFoundations.Laurent (Op)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

variable (L n) in
abbrev Sht.Ground : Type := Op (Sht.consts (matrices L) n).lin

variable (L n) in
theorem Sht.exists_ground : ∃ e : SitedFieldEmbedding (Far.Const L) (consts (matrices L) n).lin,
    ∀ {ι : Type} [Finite ι] (C : (Far.Const L).Sub ι), (consts (matrices L) n).incl (e C) = const _ n C :=
  (consts (matrices L) n).incl.exists_lift _ (by simp)

instance : RamanujanBound.IsHard (Sht.consts (matrices L) n).lin := .map (Sht.exists_ground L n).choose.toEmb

instance : CharZero (Sht.Ground L n) := charZero_of_inj_zero fun m z => by_contra fun h => by
  have inj {A B : Lin} [Tensor A] [Tensor B] (e : SitedFieldEmbedding A B) : Function.Injective (Op.mapHom e.toHom) := fun _ _ h =>
    Op.graph_inj.1 (e.isometry.injective (by simpa using congrArg Op.graph h))
  obtain ⟨e, -⟩ := Sht.exists_ground L n
  have a : (m : Op (Far.Const L)) = 0 := inj e (by simpa only [map_natCast, map_zero])
  have b := (Nat.cast_ne_zero (R := ℚ) |>.2 h).isUnit.map (Volume.ofMap.comp (Adic.Scalars.val.comp ((matrices L).rat.scalars Adic.Admissible.const)))
  rw [map_natCast, ← map_natCast (Op.mapHom (Integers.constants L).incl.toHom), a, map_zero, isUnit_zero_iff] at b
  simpa only [map_zero, map_one, zero_ne_one] using
    congrArg (Op.mapHom e.toHom) (inj (Integers.constants L).incl (a₁ := 0) (a₂ := 1) (by simpa only [map_zero, map_one]))

instance : Algebra ℚ (Sht.Ground L n) :=
  have := (algebraMap (Laurent.Scalar (Sht.Ground L n)) (Sht.Ground L n)).charZero
  .compHom _ (Rat.castHom (Laurent.Scalar (Sht.Ground L n)))

instance : Variety.HasPoints (Sht.Ground L n) (Op (Sht (matrices L) n)) := by
  obtain ⟨I, 𝒰, σ, h⟩ := Sht.exists_points (matrices L) n
  obtain ⟨e, k⟩ := Sht.exists_ground L n
  refine Variety.hasPoints_of_emb ((e.upow 𝒰).comp σ) fun C => ?_
  obtain ⟨A, -, a⟩ := (Sht.consts (matrices L) n).incl_mem C
  obtain rfl := (Sht.consts (matrices L) n).incl.isometry.injective ((k A).trans a)
  simp [k, h]

theorem Setting.exists_variety (𝓖 : Setting L n) (s : Finset (Exponent n)) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (f : E →+ Exponent n)
    (X : Variety (Sht.Ground L n) E (2 * frank n)), ↑s ⊆ Set.range f ∧ X.numbers = 𝓖.numbers.comap f :=
  let _ := Variety.algebraAlong ℚ (Variety.emb (Sht.Ground L n) (Op (Sht (matrices L) n)))
  Variety.Cover.exists_variety 𝓖.isUnits 𝓖.stable (by simp [NeZero.pos]) (𝓖.upLow_tame.hasRays (Volume.Exact.rich _) scales_heights fun _ h _ => h.grows)
    (forall_heights.2 fun s m ψ => s.agree_of_gap (ψ := fun _ => ψ) ((𝓖.agrees m ψ).comp (tendsto_fst.mono_right Nat.hyperfilter_le_atTop))
      ((𝓖.agrees m ψ).comp (tendsto_snd.mono_right Nat.hyperfilter_le_atTop))) (by unfold cube; fun_prop) (one_pos.trans_eq 𝓖.vol_cube.symm) s

end Grand
