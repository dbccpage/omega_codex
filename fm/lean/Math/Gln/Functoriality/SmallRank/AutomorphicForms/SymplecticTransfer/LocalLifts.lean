import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc WeilDeligneTheory
def hprod {K : Type} [Field K] [NumberField K] {α : Type} (S : Multiset α) (ω : α → Hecke K) : Hecke K where
  χ := (S.map fun a => (ω a).χ).prod
  cont := by
    induction S using Multiset.induction_on with
    | empty => exact continuous_const
    | cons a S ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact (ω a).cont.mul ih
  triv x := by
    induction S using Multiset.induction_on with
    | empty => rfl
    | cons a S ih => rw [Multiset.map_cons, Multiset.prod_cons, MonoidHom.mul_apply, ih, (ω a).triv, mul_one]
variable (A : AutomorphicLFunctionHypotheses) {K : TotallyRealSubfield}
include A
theorem hprod_loc (S : Multiset (UC K.K)) (ω : UC K.K → Hecke K.K) (h : ∀ π ∈ S, π.1.2.IsCC (ω π)) :
    ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, ∀ w : (pt K v).W, ((hprod S ω).χ (localIdeleEmbedding₂ v (weilReciprocityMap (pt K v) w)) : ℂ) =
      (sat (parI S (.inl v))).prod ^ (-WeilDeligneTheory.deg (pt K v).k (pt K v).P w) := by
  induction S using Multiset.induction_on with
  | empty => exact .of_forall fun v w => by simp [hprod, parI, sat]
  | cons a S ih =>
    filter_upwards [ih fun π hπ => h π (Multiset.mem_cons_of_mem hπ), A.par_unr a] with v e u w
    have := A.cc_loc (pt K v) a.1.2 (h a (Multiset.mem_cons_self ..)) u w
    rw [Hecke.loc_eq] at this
    have e := e w
    simp only [hprod, parI, sat, Multiset.map_cons, Multiset.prod_cons, Multiset.cons_bind,
      Multiset.map_add, Multiset.prod_add, mul_zpow, MonoidHom.mul_apply, Units.val_mul] at e this ⊢
    rw [e]; exact congrArg (· * _) this
theorem form_iff {n} {S : Multiset (UC K.K)} : Form' n S ↔ Form n S := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨ω, h, e⟩
    filter_upwards [hprod_loc A S ω h] with v hv
    have := hv ⟨_, (weil.phi (pt K v)).1⟩
    rw [show (hprod S ω).χ = 1 from e] at this
    simpa [(weil.phi (pt K v)).2.1] using this.symm
  · choose ω hω using fun π : UC K.K => π.1.2.exists_cc
    refine ⟨ω, fun π _ => hω π, ?_⟩
    change (hprod S ω).χ = (Hecke.one K.K).χ
    rw [A.hecke_one (hprod S ω) ?_]
    filter_upwards [h, hprod_loc A S ω fun π _ => hω π] with v e u
    ext a
    obtain ⟨w, rfl⟩ := A.W.rc.surj (pt K v) a
    rw [Hecke.loc_eq]
    refine (u w).trans ?_
    rw [e]; simp
omit A in
theorem lift_of {LL LR} (l : LanglandsDiscreteSeriesPackets LR) (p : SymplecticLiftLocalGlobal LL LR) {S0 n} {ψ : GlobalAddCharacter K.K S0} {m : SymplecticMeasureData K.K S0 n} {σ S}
    (hn : 0 < n) (c : SymplecticTransfer.IsCusp m σ) (g : SymplecticTransfer.Generic ψ m σ) (f : Form' n S) (h : IsFunctorialLift₂ LR ψ m σ S) :
    Lift LL ψ m σ S := ⟨p K S0 n ψ m σ S hn c g f h, fun w lam E r e => by
  rw [h.1 w E e]; exact (l n E lam r).symm⟩
theorem up_of {LL LR} (l : LanglandsDiscreteSeriesPackets LR) (p : SymplecticLiftLocalGlobal LL LR) (t : SymplecticGlobalLiftExistence LR) (K : TotallyRealSubfield) (S0 n) (ψ : GlobalAddCharacter K.K S0)
    (m : SymplecticMeasureData K.K S0 n) (σ) (hn : 0 < n) (c : SymplecticTransfer.IsCusp m σ) (g : SymplecticTransfer.Generic ψ m σ) :
    ∃ S, Form n S ∧ Lift LL ψ m σ S :=
  have ⟨S, f, h⟩ := t K S0 n ψ m σ hn c g
  ⟨S, (form_iff A).1 f, lift_of l p hn c g f h⟩
theorem down_of {LL LR} (l : LanglandsDiscreteSeriesPackets LR) (p : SymplecticLiftLocalGlobal LL LR) (t : SymplecticAutomorphicDescent LR) (K : TotallyRealSubfield) (S0 n) (ψ : GlobalAddCharacter K.K S0)
    (m : SymplecticMeasureData K.K S0 n) (S) (hn : 0 < n) (f : Form n S) :
    ∃ σ, SymplecticTransfer.IsCusp m σ ∧ SymplecticTransfer.Generic ψ m σ ∧ Lift LL ψ m σ S :=
  have ⟨σ, c, g, h⟩ := t K S0 n ψ m S hn ((form_iff A).2 f)
  ⟨σ, c, g, lift_of l p hn c g ((form_iff A).2 f) h⟩
end AutomorphicRepresentationsGL.Sp
