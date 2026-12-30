import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Sheet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Lifts
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Jet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.LowerScalars
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.UnramifiedValues
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.JetScalars
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open Filter Topology Loc IsLocalRing Ultra
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {T T' Λ Λ' R A : Type}
  [CommRing Λ] [IsLocalRing Λ] [IsDomain Λ] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [PComplete p T] [IsAdicComplete (maximalIdeal T) T]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ']
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[p]) A]
  [FiniteDimensional (Ultra ℂ_[p]) A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) A]
  [NormedAlgebra (PadicAlgCl p) (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) ℂ_[p] (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) (Ultra ℂ_[p]) A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  [Module.Free R A]

set_option maxHeartbeats 1000000 in
theorem IsSheet.exists_onJet {X : Z.Family B.toZ L Λ} {P} {ι : Λ →+* A} {α : B.PrimesAboveP L → Fin W.N → Rˣ} (h : IsSheet W X P ι α) (𝔰 : Source B) (hW : 0 < W.κ)
    {Y : Z.Family B.toZ L T} (hY : HasLims B W Y) (hΘ : ∀ S [Fact (IsLevel L.toSubgroup S)], Y.S₀ ⊆ S → (𝔰.values W).HasΘ hY.forms 1 S)
    (hμ : Deep.HasMu L.toSubgroup) (sq : ∀ x ∈ hY.forms.pts, Scal.al B (cen B L (Y.π x)) ^ 2 = 1) {q : T →+* Λ} (fin : q.Finite)
    (ov : ∀ x ∈ P, x.comp q ∈ hY.forms.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsConj 1 (Y.π (x.comp q) m))
    (f : T →+* Λ') [IsLocalHom f] {κ : Λ' →+* A} (point : IsPoint κ) (inj : Function.Injective κ) (comp : ι.comp q = κ.comp f)
    (generic : ∀ v : B.PrimesAboveP L, Generic fun i => Par.unr v.K (α v i)) :
    ∃ 𝔏 η, Nonempty (OnJet (Ultra ℂ_[p]) (𝔰.values W) 𝔏 hY.forms f κ η) ∧ ∀ v i u, (η v i u).1 = algebraMap R A (Par.unr _ (α v i) u).1 := by
  have := X.isNoetherianRing
  have := X.complete
  have := isLocalHom_of_finite fin
  have mp : (p : Λ) ∈ maximalIdeal Λ := by simpa only [map_natCast] using map_nonunit q _ (PComplete.mem_maximalIdeal p T)
  have : PComplete p Λ := .of_mem _ mp
  obtain ⟨C, r, wt, cov, lin, nil⟩ := h.cover
  have dense : Fam.Dense (· ∈ P) := fun a z => cov.sharp.elim fun c s => (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Λ).ne_top).le <|
    Ideal.mem_iInf.2 fun k => Ideal.mem_of_dvd _ (s k a fun x m => by rw [z x m, norm_zero]; positivity) (Ideal.pow_mem_pow mp k)
  have lim (x) (m : x ∈ P) := (h.lims x (h.sub m)).choose_spec.2
  have loc (x) (m : x ∈ P) : ∀ᶠ m in NatHyperfilter, ∀ v, (Y.π (x.comp q) m).H B.ι v = (X.π x m).H B.ι v ∧ ((Y.π (x.comp q) m).Unr v → (X.π x m).Unr v) := by
    filter_upwards [(ov x m).2, (lim x m).basic] with m c b v
    have := (Fam.Partner.locWell.2.2.2 _ _ 1 (Aut.tc b.le_E) c).2.2 v
    rw [one_smul] at this
    exact ⟨congrArg (Polynomial.map _) this.1, this.2.2.2.1⟩
  let Z : Z.Family B.toZ L Λ := { X with
    pts := P, countable := X.countable.mono h.sub, dense, S₀ := Y.S₀, level := Y.level
    norm_lt := fun x m => X.norm_lt x (h.sub m)
    consts := fun c => (X.consts c).imp fun _ k x m => k x (h.sub m)
    residue := fun a => let ⟨c, b, k, u⟩ := X.residue a; ⟨c, b, fun x m => k x (h.sub m), u⟩
    field := fun x m => X.field x (h.sub m)
    rank := fun x m => X.rank x (h.sub m)
    unr := fun x m v n => (Y.unr _ (ov x m).1.1 v n).mp ((loc x m).mono fun _ h => (h _).2)
    H := fun w => (Y.H w).map q
    H_smul := fun w g m => by rw [Y.H_smul w g m]
    euler := fun x m v n i => by
      rw [Polynomial.coeff_map]; exact (Y.euler _ (ov x m).1.1 v n i).congr ((loc x m).mono fun _ h => by rw [(h _).1]) }
  have all (x) (m : x ∈ P) : x ∈ Z.pts ∧ ∃ y : Pt p Λ, y.x = x ∧ IsLim B W L (Z.π x) Z.S₀ y.C := by
    obtain ⟨y, e, l⟩ := h.lims x (h.sub m)
    obtain ⟨z, -, k⟩ := (ov x m).1.2
    refine ⟨m, y.up (le_sup_left (b := z.C)), e, { l with level := Y.level, unr := Z.unr x m, rat := fun v n => ?_ }⟩
    filter_upwards [k.rat v n, loc x m] with m a b i
    obtain ⟨t, ht, e⟩ := (b _).1 ▸ a i
    exact ⟨t, ⟨(le_sup_right : z.C ≤ y.C ⊔ z.C) ht.1, ht.2⟩, e⟩
  have hZ : HasLims B W Z := dense.mono all
  have isΘ (S) [Fact (IsLevel L.toSubgroup S)] (le) := (hΘ S le).spec (X₁ := hZ.forms) q fun x m => ov x m.1
  have eΘ (S) [Fact (IsLevel L.toSubgroup S)] (le) := congrFun ((isΘ S le).hasΘ.unique (𝔰.laws hW) (isΘ S le))
  obtain ⟨K, cauchy⟩ := cov.cauchy ι lin nil
  have : Nonempty hZ.forms.pts := by_contra fun n => one_ne_zero (hZ 1 fun x h => (n ⟨x, h⟩).elim)
  obtain ⟨𝔏, has⟩ := exists_limit (fun x : hZ.forms.pts => x.1) ι (fun x => Z.norm_le x.2.1) fun g M k => cauchy g M fun x m => k ⟨x, all x m⟩
  obtain ⟨e, emb⟩ := exists_embSeq L B
  have unr (x) (m : x ∈ hZ.forms.pts) := h.unr x (h.sub m.1)
  have jet := exists_jet (ι := ι) 𝔏 (isPoint_of_finite fin (comp ▸ point.comp f)) has unr
    (fun x m => (congrArg (Scal.al B · ^ 2) ((lim x m.1).cen_congr (ov x m.1).2)).symm.trans (sq _ (ov x m.1).1)) emb α generic
    fun v i => let ⟨n, a, b, c, d⟩ := h.euler e emb v i; ⟨n, a, b, c, fun x m => d x (h.sub m.1)⟩
  obtain ⟨J, eι, eη, max, cc⟩ := jet
  have comp : J.ι.comp q = κ.comp f := by rw [eι, comp]
  have hT := J.takes_of_unr 𝔰 hW unr (fun x m t => funext₂ fun n χ => by
      rw [Scal.scal_eq, Scal.scal_eq, (cc x m).1]
      refine congrArg (· * _) (Finset.prod_congr rfl fun v _ => ?_)
      refine (mul_div_cancel_right₀ _ (by simp)).trans (.trans ?_ (mul_div_cancel_right₀ _ (by simp)).symm)
      congr 1
      exact MonoidHom.ext fun u => (cc x m).2 v _ (Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers _ u))
    (cov.sharp.imp fun c s k a b => s k a fun x m => b x (all x m)) (fun c => (Z.consts c).imp fun _ k x m => k x m.1)
    (fun v n i => ⟨_, fun x m => Z.euler x m.1 v n i⟩) fun S _ le => (isΘ S le).hasΘ
  have lev : IsLevel L.toSubgroup (Y.S₀ ∪ X.S₀) := ⟨Y.level.1.union X.level.1, Y.level.2.trans Set.subset_union_left⟩
  let F : Forms B W L Λ := { hZ.forms with
    S₀ := Y.S₀ ∪ X.S₀
    lim := fun x m => m.2.imp fun y ⟨e, l⟩ => ⟨e, { l with level := lev, unr := fun v n => l.unr v (n ∘ .inl), rat := fun v n => l.rat v (n ∘ .inl) }⟩ }
  let J' : Jet F R A := { J with }
  have same (S) [Fact (IsLevel L.toSubgroup S)] : (𝔰.values W).IsΘ F 1 S = (𝔰.values W).IsΘ hZ.forms 1 S :=
    funext fun _ => propext ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have same' (S) [Fact (IsLevel L.toSubgroup S)] : (𝔰.values W).Θ F 1 S = (𝔰.values W).Θ hZ.forms 1 S := congrArg Classical.epsilon (same S)
  have rd := J'.hasAnalyticScalars_of_patched 𝔰 hW max ((h.patched F (fun _ m => h.sub m.1) rfl).imp fun _ k S T a b => k S T a fun v m => b v (.inr m))
    (Z.countable.mono fun _ m => m.1) (fun v n i => ⟨_, J.has _ _ fun x => Z.euler x x.2.1 v (n ∘ .inl) i⟩)
    fun ω c s m => (exists_cen hZ ω c s m).elim fun a l => ⟨_, J.has _ _ l⟩
  obtain ⟨c, y, sc⟩ := (rd.hasScalars hW).exists_scalar (ν := 1) (Ultra ℂ_[p])
    (fun S _ le => by rw [Values.HasΘ, same, same']; exact hT S fun _ m => le (.inl m)) hμ
  have sc : J.ScalarsFrom (𝔰.values W) (fun v => 𝔰.F v.K) (𝔰.𝒱 W) c y F.S₀ := fun S _ le t => by
    have := sc S le (fun _ _ _ _ => rfl) t
    unfold Jet.Interp at this
    rwa [same'] at this
  obtain ⟨z⟩ := J.multivector_of_scalar (Ultra ℂ_[p]) (.of 𝔰 hW) hμ .one hT c y fun S _ w => sc.lower (Ultra ℂ_[p]) lev (𝔰.laws hW) hT hμ (fun w n => by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob L
    refine ⟨_, hZ.euler (φ := ⟨φ, hφ.1⟩) (a := 1) .one (fun m => n (Y.level.2 m)) (fun x m v ⟨g, hg, e⟩ => Z.euler x m v fun k => n ?_) (fun _ _ => rfl) hφ (by simp)⟩
    have := Y.level.1.1 _ (inv_mem hg) _ k
    rwa [← e, inv_smul_smul] at this) S w.sub w.tame
  have desc (S) [Fact (IsLevel L.toSubgroup S)] (le t) := (edge B L S).exists_isOver_of_finite q fin (eΘ S le t ▸ ((hT S le fun _ _ _ _ => rfl).2 t).1)
  have ker : RingHom.ker q ≤ RingHom.ker f := fun a (z : _ = _) => inj (a₂ := 0) (by simpa [z] using (RingHom.congr_fun comp a).symm)
  refine ⟨_, _, ⟨{ Λ, X := hZ.forms, q, ι := J.ι, comp, S₀_eq := rfl, Θ_eq := eΘ, Z := z, isOver := fun S _ le t => ?_, val_eq := fun S _ le t => ?_ }⟩,
    fun v i u => by rw [← eη]; rfl⟩ <;> obtain ⟨y, o, e⟩ := desc S le t <;> rw [← e _ f ker]
  · exact Edge.isOver_map _ _ o
  rw [eΘ S le, ← e _ q le_rfl]
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] (Ultra ℂ_[p])
  filter_upwards [(edge B L S).val_spec J.point q o, (edge B L S).val_spec point f o] with χ a b
  rw [a, b, comp]

end ArtinSoluble.L.Multivectors.Germ
