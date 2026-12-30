import Gln.GaussianModel.ArthurParameters.Tower.Lift.Functor
import Gln.GaussianModel.ArthurParameters.Tower.Lift.FibreRegularity
import Gln.GaussianModel.ArthurParameters.Tower.Lift.ExternalProductClass

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Spectator Function Pairing Module
open RamanujanBound.Lift (Nil Sequence Resolves eqns)

noncomputable section

variable {k : Type} [Field k] {q : ℕ} {P : Variety k} {𝔏 : (base k q).Alg} [Nonneg 𝔏] (c : Segre q P) {B : P.Params}

def Boxed.res {𝒜 : P.Alg} {I : Ideal P.A} [P.Homog I] {R : Type} [Ring R] {C : LenCat k} {M : GrMod 𝒜.deg C} (h : LiesOn I M) (U : C ⥤ ModuleCat.{0} R) [U.Additive]
    {N : Spectator.Sheaf 𝔏} {Z} (x : Boxed (h.module.map U) N Z) : Boxed (M.map U) N (((c.cutHom 𝒜 𝔏 I).res R).obj Z) :=
  have e g (s : k) : (h.module.map U).act g g (algebraMap k _ s) = (M.map U).act g g (algebraMap k _ s) :=
    U.congr_map ((congrArg _ ((toCutAlg 𝒜 I).commutes s).symm).trans (h.act_toCut ..))
  ⟨fun a => ⟨(x.at' a).ι, (x.at' a).π, fun s v => ((x.at' a).ι_smul s v).trans (e _ s =≫ _), fun v i => ((x.at' a).ι_π v i).trans (e ..), (x.at' a).total⟩, fun a b s t v => by
    have act z : (((c.cutHom 𝒜 𝔏 I).res R).obj Z).act a b z = Z.act a b (cutBox 𝒜 𝔏 I z) :=
      GrMod.ext_degree (box 𝒜 𝔏).deg a b (f' := (Z.act a b).comp (cutBox 𝒜 𝔏 I).toAddMonoidHom)
        (fun g z m n => (GrMod.act_of_ne _ m n).trans (Z.act_of_ne ((c.cutHom 𝒜 𝔏 I).mem g z m) n).symm) (fun _ => GrMod.restrict_act _ _ (c.cutHom 𝒜 𝔏 I).mem Z) z
    exact (_ ≫= (act _).trans (congrArg _ (cutBox_mul ..))).trans ((x.act a b _ t v).trans (U.congr_map (h.act_toCut ..) =≫ _))⟩

omit [Nonneg 𝔏] in
theorem Segre.additive_push {𝒜 : P.Alg} {R : Type} [Ring R] [BigLength R] {f : (c.axes 𝒜).Mod R → ℝ} (h : TriAdditive f) (W : Bundle 𝔏) :
    TriAdditive fun E => f ((FinPart.map (c.push 𝒜 R W)).obj E) := h.comp _

variable [P.Projective] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] (O : π.Operators 𝒞)
  {z : P.Point} (hz : z ∈ π.Z)

theorem exists_pairing (perfect : (P.cut B.ideal).Perfect (cutSheaf B.ideal z)) (d : ℕ) : ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {A : ι → 𝒞} {w : ι → Bundle 𝔏 →₀ ℝ},
    Pairwise (Disjoint on A) → (∀ i, IsBoundedBundleCombination d (w i)) → ∀ C : LenCat k, ∃ α : ((c.cut B.ideal).big (cutAlg O.toAlg B.ideal) 𝔏).Mod (large C).R → ℝ,
    TriAdditive α ∧ (∀ E, |α E| ≤ K * ‖E‖) ∧ ∀ {M : GrMod O.deg C} {N Z}, Boxed M N Z → (Lift.under M).el.Regular c.S.deg 0 → LiesOn B.ideal M →
      ∃ E, Nonempty (((c.cutHom O.toAlg 𝔏 B.ideal).push (large C).R).obj E.obj ≅ (Axes.of _ _).obj (Z.map (large C).F)) ∧
        α E = ∑ i, Finsupp.linearCombination ℝ (euler N d) (w i) * c.cls O B.ideal hz M (A i) := by
  have admits := c.admits O B.ideal hz perfect
  obtain ⟨K, le⟩ := (c.cut B.ideal).exists_sum_abs_cls_push_le_mul_norm 𝔏 (s := c.setting O B.ideal z) (c.fibreColourSections O B.ideal hz) admits d
  refine ⟨K, fun {ι _ A w} dis cheap C => ?_⟩
  have add i := (admits.cls_additive (R := (large C).R) (c.fibreColourSections O B.ideal hz)).map (Pi.evalAddMonoidHom _ (A i))
  refine ⟨_, ?_, fun E => (Finset.abs_sum_le_sum_abs ..).trans (le _ E dis cheap), fun {M N Z} x reg h => ?_⟩
  · exact .sum (fun i => .sum (fun W => ((c.cut B.ideal).additive_push (add i) W).const_mul (w i W)) _) _
  have i := ((c.cutHom O.toAlg 𝔏 B.ideal).pushOf _).app _ ≪≫ (Axes.of _ _).mapIso ((Boxed.res c h (large C).F (isBoxed _ N)).iso (x.map (large C).F))
  have fin : isFin _ ((((c.cut B.ideal).big (cutAlg O.toAlg B.ideal) 𝔏).of (large C).R).obj (boxed (h.module.map (large C).F) N)) :=
    ((c.cutHom O.toAlg 𝔏 B.ideal).esize_push ..).symm.trans_lt ((isFin_regular (c.coords.good (x.regular c reg) _)).of_iso i.symm)
  have good (n : ℕ) : ((c.toCoords.cut B.ideal).axes (cutAlg O.toAlg B.ideal)).Good (h.module.map (large C).F) (n • c.S.deg) :=
    (c.toCoords.cutHom O.toAlg B.ideal).good_res_iff.1 ((c.good reg (large C) n).of_iso (Functor.mapIso _ (.symm
      (GrMod.isoMk (fun _ => .refl _) fun a b x => (large C).F.congr_map ((h.act_toCut a b _).trans (M.act_decompose a b x))))))
  refine ⟨⟨_, fin⟩, ⟨i⟩, Finset.sum_congr rfl fun j _ => ?_⟩
  rw [c.cls_eq O _ hz h, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  exact Finset.sum_congr rfl fun W m => (congrArg _ ((c.cut B.ideal).value (add j) good (isFin_regular good) fin ((cheap j).degrees W m).2)).trans (mul_assoc ..).symm

set_option maxHeartbeats 600000 in
theorem exists_big (p : ℕ) [Fact p.Prime] [CharP k p] (acyclic : Acyclic 𝔏 (1 : ℤ)) (reg : P.RegularSeq O.B (B.forms.map Form.val))
    (perfect : (P.cut B.ideal).Perfect (cutSheaf B.ideal z)) (d : ℕ) : ∃ (b : ℕ) (Z : Fin (c.r + 1) → ℝ), ∀ {ι : Type} [Fintype ι] {A : ι → 𝒞}
    {w : ι → Bundle 𝔏 →₀ ℝ}, Pairwise (Disjoint on A) → (∀ i, IsBoundedBundleCombination d (w i)) → ∀ t ≥ (0 : ℝ), ∃ ν, HasFunctor c.coords (inl O.toAlg 𝔏 '' eqns O.toAlg B) b ν ∧
    ∀ {C : LenCat k} (M : GrMod O.deg C) N, (Lift.under M).el.Regular c.S.deg 0 → Nil (eqns O.toAlg B) M → LiesOn B.ideal M → ν C (boxed M N) =
      t * (∑ n, Z n * finrank k (N.mod.deg (n.1 : ℤ)) * len (M.obj (n.1 • c.S.deg)) + ∑ i, Finsupp.linearCombination ℝ (euler N d) (w i) * c.cls O B.ideal hz M (A i)) := by
  obtain ⟨v, std⟩ := Axes.exists_standard (c.regular (acyclic_of_resolvable O.resolvable c.polarises) acyclic)
  obtain ⟨v₀, std₀⟩ := Axes.exists_standard ((c.cut B.ideal).regular (acyclic_cut O.resolvable c.polarises reg) acyclic)
  choose u turns using fun j => Axes.eventually_turns (c.big O.toAlg 𝔏) ((P.fst _).deg (B.deg j))
  obtain ⟨s, b₀, hv⟩ : ∃ s : Scale c.r, s.b₀ = 0 ∧ s.v = v + v₀ + ∑ j, u j := ⟨⟨1 / 10, by simp, le_rfl, 0, _⟩, rfl, rfl⟩
  obtain ⟨K, pairing⟩ := exists_pairing (𝔏 := 𝔏) c O hz perfect d
  refine ⟨s.b₁.toNat, fun n => 4 * K * s.C * (s.coef n).re, fun {ι _ A w} dis cheap t pos => ?_⟩
  choose α add le value using pairing dis cheap
  have key (C : LenCat k) := by
    have same (A : Type) [Ring A] [Algebra k A] : SameChar A (large C).R :=
      ⟨p, Fact.out, by simp [← map_natCast (algebraMap k A)], by simp [← map_natCast (algebraMap k (large C).R)]⟩
    have std := (std s (by omega) (large C).R).choose_spec
    exact RegularTorsion.exists_functor (W := large C) (T := B) (𝔸 := c.big O.toAlg 𝔏)
      (P := fun M : GrMod (box O.toAlg 𝔏).deg C => (Lift.under M).el.Regular c.coords.S.deg 0 ∧ Nil (inl O.toAlg 𝔏 '' eqns O.toAlg B) M)
      ⟨fun h => c.coords.good h.1 _, fun h v => (h.2 _ ⟨_, ⟨v, rfl⟩, (algebraMap_fst _).symm⟩).exists⟩ std b₀ (β := c.toBase O.toAlg 𝔏)
      (chart_lo (ε := s.ε) (s.le.trans (by linarith [Real.two_le_pi])) fun j =>
        turns j s (hv ▸ le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ j))) _ _ std)
      (c.nonempty_reduction 𝔏 reg _).some (std₀ s (by omega) (large C).R).choose_spec ((add C).const_mul t) (mul_nonneg pos K.cast_nonneg)
      fun E => by grw [abs_mul, abs_of_nonneg pos, le, mul_assoc]
  choose D Φ additive ln res using key
  classical
  refine ⟨fun C M => if h : _ then len ((Φ C).obj ⟨M, h⟩) else 0, fun C => ⟨D C, Φ C, additive C, fun M => by dsimp only; rw [dite_eq_left M.2],
    fun K dd h => res C _ _ dd fun n m => ?_⟩, fun {C} M N r nil h => ?_⟩
  · rw [Finset.mem_Icc] at m
    lift n to ℕ using m.1
    rw [natCast_zsmul]; exact h n (by omega)
  obtain ⟨E, ⟨i⟩, e⟩ := value C (isBoxed M N) r h
  refine (dite_eq_left ⟨(isBoxed M N).regular c r, (isBoxed M N).nil nil⟩).trans ((ln C _ E i).trans ?_)
  rw [e, mul_add, add_left_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : len ((boxed M N).obj (n.1 • c.coords.S.deg)) = finrank k (N.mod.deg (n.1 : ℤ)) * len (M.obj (n.1 • c.S.deg)) := by
    have := Abelian.hasFiniteBiproducts (C := GrMod O.deg C); have := Abelian.hasFiniteBiproducts (C := C)
    rw [c.nsmul_deg, ← Sheaf.finrank_part]
    exact (len_congr ((GrMod.eval O.deg C (n.1 • c.S.deg)).mapBiproduct fun _ : Fin (finrank k (N.Part (n.1 : ℤ))) => M)).trans (by simp [len_biproduct])
  exact (congrArg _ this).trans (by ring)

end

end ArthurParameters.Tower
