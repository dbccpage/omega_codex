import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Linkage.AbstractComplexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.OperatorAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.ModuleLinkage
open CategoryTheory Gal RankInduction₂ RankInduction₂.Purity₃ RankInduction₂.Purity₃.ModuleAnnihilators RankInduction₂.Purity₃.TowerConstituents IsLocalRing
open Pat (OO StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {R R' K : Type} [CommRing R] [CommRing R'] [Field K]

abbrev left {L L' : Type} (M : GeometricPointModule K (L ⊕ L')) (g : R →+* M.k) : GeometricPointModule R L := ⟨M.k, M.V, g, fun l => M.ρ (.inl l)⟩

theorem exists_scalars {L E : Type} [Ring E] [Algebra R E] (a : L → E) (θ : L → R) (I : Ideal (Pol R L)) [I.IsTwoSided] : ∃ B : Subalgebra R E,
    (∀ l t, X R l - algebraMap R _ t ∈ I → θ l = t → a l ∈ B) ∧ ∀ e ∈ B, ∃ q, evA R a q = e ∧ (evA R θ q = 1 → q - 1 ∈ I) := by
  refine ⟨Subalgebra.map (evA R a) (AlgHom.equalizer (Ideal.Quotient.mkₐ R I) ((Algebra.ofId R _).comp (evA R θ))), fun l t m e => ?_, ?_⟩
  · have x : evA R θ (X R l) = t := (evalAlgHom_single_of (k := R) θ l).trans e
    subst x
    exact ⟨X R l, (Ideal.Quotient.eq (I := I)).2 m, evalAlgHom_single_of (k := R) a l⟩
  · rintro _ ⟨q, eq, rfl⟩
    have : q - algebraMap R _ (evA R θ q) ∈ I := (Ideal.Quotient.eq (I := I)).1 eq
    exact ⟨q, rfl, fun o => by rwa [o, map_one] at this⟩

section
variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) D.K n →+* R)

def rep : 𝔣.Ops 𝔫 →+* End (𝔣.cx τ g) := (𝔣.exists_opHom τ g).choose
theorem rep_eq : ⇑(rep τ g) = 𝔣.op τ g := (𝔣.exists_opHom τ g).choose_spec

theorem op_smul (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) (T : 𝔣.Ops 𝔫) : 𝔣.op τ g (fun i => a i • T i) = g (𝔣.x a) • 𝔣.op τ g T := by rw [Frame.op, Sh.Num.op, Sh.patchOp_smul]; rfl

theorem op_comm {U : 𝔣.Ops 𝔫} (l : 𝔣.IsLetter U) (v k) : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g (U * 𝔫.hecke _ S _ v k)) (𝔣.op τ g (𝔫.hecke _ S _ v k * U)) := by
  apply Sh.patchOp_htpy; exacts [ThetaCoefficients.isAE_comp_lim (g.comp 𝔣.ι), l.comm v k]

theorem cones_zero {ι G : Type} [Group G] {b : ℤ} (Z : Sh.Kos ι (Rep.{0} R G)) (h : ∀ i > b, Limits.IsZero (Z.C.X i)) : ∀ l, ∀ i > b, Limits.IsZero (((Sh.Kos.cones l).obj Z).C.X i)
  | [] => h
  | _ :: l => fun i k => (CochainComplex.mappingCone.isZero_X_iff ..).2 ⟨cones_zero Z h l _ (by omega), cones_zero Z h l _ k⟩

theorem sharp_above {B : ℕ → Type} [∀ j, CommRing (B j)] [∀ j, Algebra ℤ_[p] (B j)] (y : Sh.Datum n (Sh.StageRingProduct B) S) {V : Sh.Tower n 𝔫.K B} (h : ∀ i, Sh.Within b (V i))
    (x : _ →+* R) : ∀ i > (b : ℤ), Subsingleton (((𝔫.cx S x ⊥).obj ((𝔫.sharp y).obj V)).X i) :=
  have z (i : StageIndex₂) : ∀ k > (b : ℤ), Limits.IsZero (((𝔫.sharp y).obj V i).X k) := cones_zero ((Sh.Kos.ofNat _ (𝔫.symAt_comm y i) fun a => y.s a.1 a.2 i).obj (V i))
    (fun k l => (MonoidalCategory.tensorRight (𝔫.chartMod y i)).map_isZero (h i k (by omega))) _
  Sh.patch_above _ _ _ _ _ z

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp rep
variable {τ}

theorem perf (dp : S.IsDeep) {u} (h : 𝔫.IsFin 𝔣.y.st u τ) : Sh.Perf (p : R) (𝔣.cx τ g) ∧ ∃ b, ∀ i > b, Subsingleton ((𝔣.cx τ g).X i) := by
  have ok := 𝔣.small.ok dp fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)
  obtain ⟨b, w⟩ := (h.isTower ok).within
  have ae : Sh.FactorsThroughGerm (g.comp 𝔣.x) := (ThetaCoefficients.isAE_comp_lim 𝔣.ι).comp g
  exact ⟨h.perf ok ae (.inl rfl), b, sharp_above _ w _⟩

variable {g}
seal Frame.cx Frame.op

theorem lies {L : Type} (o : L → 𝔣.Ops 𝔫) {φ : R →+* R'} {g'} (e : φ.comp g = g') : Lies φ (fun l => rep τ g (o l)) fun l => rep τ g' (o l) := by
  subst e; rw [rep_eq, rep_eq]; exact (𝔣.exists_iso τ g φ).imp fun _ h l => h (o l)

theorem rep_mem (B : Subalgebra R (End (𝔣.cx τ g))) {Z} (z : ∀ T ∈ Z, rep τ g T ∈ B) (h : ∀ a : HIx S, rep τ g (𝔫.hecke _ S _ a.1.1.1 a.2) ∈ B) :
    ∀ T ∈ 𝔣.polys Z, rep τ g T ∈ B := by
  refine Subring.closure_le (t := B.toSubring.comap (rep τ g)).2 ?_
  rintro T (m | ⟨v, k, rfl⟩ | ⟨a, rfl⟩)
  · exact z T m
  · by_cases m : v ∈ S.primes
    · rw [show (𝔫.hecke _ S _ v k : 𝔣.Ops 𝔫) = 0 from funext fun i => by rw [Sh.Num.hecke, Sh.Oper.hecke, if_pos ⟨v, m, rfl⟩]; rfl]; exact Subring.zero_mem _
    · exact h ⟨⟨⟨v, fun w => m (w.mem S)⟩, m⟩, k⟩
  · have := op_smul τ g a 1
    rw [← rep_eq, (rep τ g).map_one] at this
    exact (congrArg (fun f : End (𝔣.cx τ g) => f ∈ B) this).mpr (B.smul_mem B.one_mem (g (𝔣.x a)))

theorem exists_vec {e val} (h : 𝔣.CutsOutRankOneEigenmodule τ g e val) : ∃ c : Vec (𝔣.cx τ g) (Sh.top (n + 1) 𝔫.K), (∀ T, coef c (rep τ g T) = val T) ∧
    ∀ B : Subalgebra R (End (𝔣.cx τ g)), (∀ T ∈ e.support, rep τ g T ∈ B) → ∃ f ∈ B, c.IsProj f := by
  obtain ⟨-, c, pr, k⟩ := h
  rw [rep_eq]
  exact ⟨c, k, fun B h => ⟨_, B.sum_mem fun T m => B.smul_mem (h T m) (e T), pr⟩⟩
end

seal Frame.cx Frame.op rep ComplexChoices.crit ComplexChoices.comp Frame.ord
variable (𝔞 : LevelAlphabet 𝔱 S) {τ : (𝔱.fr n S).Tower 𝔱.𝔫} {g : 𝕋 (OO W) D.K n →+* R} {val : (𝔱.fr n S).Ops 𝔱.𝔫 → R}

theorem ops_mem : ∀ l, 𝔞.ops n l ∈ (𝔱.fr n S).polys (𝔞.set n) :=
  Sum.rec (fun l => Subring.subset_closure (.inl ⟨l, rfl⟩)) fun _ => Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩))

variable (τ g) in
theorem mem_range : ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), rep τ g T ∈ (evA R fun l => rep τ g (𝔞.ops n l)).range :=
  rep_mem _ (Set.forall_mem_range.2 fun l => ⟨_, evalAlgHom_single_of (k := R) (fun l => rep τ g (𝔞.ops n l)) (Sum.inl l)⟩)
    fun a => ⟨_, evalAlgHom_single_of (k := R) (fun l => rep τ g (𝔞.ops n l)) (Sum.inr a)⟩

variable (g) in
def Scal (I : Ideal (Pol R (𝔞.L ⊕ HIx S))) : Prop := ∀ h : HIx S, X R (.inr h) - algebraMap _ _ (g ((uT _ _ n).rev h.1.1 h.2)) ∈ I

theorem scal {j} {c : Vec ((𝔱.fr n S).cx τ g) j} (k : ∀ T, coef c (rep τ g T) = val T) (ei : (𝔱.fr n S).Eigen g val) :
    Scal 𝔞 g (ann (form c fun l => rep τ g (𝔞.ops n l))) := fun h =>
  scalar_mem (rep τ g) (𝔞.ops n) k (fun l => htpy_mem c (by
    rw [rep_eq]
    obtain l | l := l
    exacts [op_comm τ g (𝔞.letter n l) _ _, Frame.hecke_comm _ τ g _ _ _ _])) fun T => (ei _ h.1.2 _ T).1

theorem val_mul {e} (h : (𝔱.fr n S).CutsOutRankOneEigenmodule τ g e val) (su : ∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys ∅) (l T) : val (T * 𝔞.ops n l) = val T * val (𝔞.ops n l) :=
  ThetaCoefficients.val_mul h su (Z := 𝔞.set n) (Set.forall_mem_range.2 (𝔞.letter n)) _ (ops_mem 𝔞 l) T

variable {g : 𝕋 (OO W) D.K n →+* K} (fx : fixed (OO W) n b S ≤ RingHom.ker g)
include fx

theorem occurs {M : GeometricPointModule K (𝔞.L ⊕ HIx S)} (s : M.Simple) (sc : Scal 𝔞 g M.ker) {g'} (e : M.g.comp g = g')
    (h : Purity₃.Sub ((ArtinAllFields.OperatorCalculus.tens M.g).cx.obj _) (fun l => (ArtinAllFields.OperatorCalculus.tens M.g).cx.map (rep (𝔱.comp n b S) g (𝔞.ops n l))) M.ρ) :
    𝔞.Occurs false b (left M g') := by
  obtain ⟨i, k⟩ := lies (τ := 𝔱.comp n b S) (𝔞.ops n) e
  replace h := (sub_congr i k).2 h
  rw [rep_eq] at h
  have c (h : HIx S) : M.ρ (.inr h) = g' ((uT _ _ n).rev h.1.1 h.2) • 1 := by
    have := sc h
    rwa [RingHom.sub_mem_ker_iff, ev_X, ev_C, Algebra.algebraMap_eq_smul_one, ← M.g.comp_apply, e] at this
  refine ⟨eq_top_iff.2 (s.ge.trans (Algebra.adjoin_le ?_)), fun r m => by rw [← e]; exact (congrArg M.g (fx m)).trans M.g.map_zero, ?_⟩
  · rintro _ ⟨l | l, rfl⟩
    · exact Algebra.subset_adjoin ⟨l, rfl⟩
    · rw [c]; exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  · rwa [show (left M g').full S = M.ρ from funext (Sum.rec (fun _ => rfl) fun h => (c h).symm)]

theorem generic [CharZero K] (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) {e val} (h : (𝔱.fr n S).CutsOutRankOneEigenmodule ((𝔱.fr n S).ord 𝔱.𝔫) g e val)
    (su : ∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys ∅) (G : Submonoid (Pol K (𝔞.L ⊕ HIx S))) : ∃ f ∈ G, ∀ (I : Ideal _) [I.IsTwoSided], Scal 𝔞 g I →
      (∀ M : GeometricPointModule K (𝔞.L ⊕ HIx S), I ≤ M.ker → (∀ g', M.g.comp g = g' → 𝔞.Occurs false b (left M g')) → ∃ f ∈ G, f ∈ M.ker) →
      Cuts (fun l => rep (𝔱.crit n b S) g (𝔞.ops n l)) (Sh.top (n + 1) 𝔱.𝔫.K) (fun l => val (𝔞.ops n l)) I f := by
  have ne : (p : K) ≠ 0 := NeZero.ne _
  obtain ⟨c, k, pr⟩ := exists_vec h
  obtain ⟨_, fin⟩ := 𝔱.isFin dp hb _ (.tail _ (.tail _ (.head _)))
  have t : InductionComplexes.Tri (fun l => rep ((𝔱.fr n S).ord 𝔱.𝔫) g (𝔞.ops n l)) (fun l => rep (𝔱.crit n b S) g (𝔞.ops n l)) fun l => rep (𝔱.comp n b S) g (𝔞.ops n l) := by
    obtain ⟨i, o, a, ex⟩ := 𝔱.triangle dp hb g ne.isUnit (le_sup_left.trans fx) (fx (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rw [rep_eq, rep_eq, rep_eq]
    exact ⟨i, o, fun _ => a _, fun j => (ex j).imp fun _ h => ⟨fun _ => h.1 _, h.2⟩⟩
  have hθ := char_eq _ (𝔞.ops n) k (.id K) (ThetaCoefficients.val_one h.has) (val_mul 𝔞 h su)
  obtain ⟨f, m, H⟩ := exists_cuts t (perf g dp fin).1 ne (perf g dp fin).2 (θ := fun l => val (𝔞.ops n l)) hθ G
  refine ⟨f, m, fun I _ sc o => ?_⟩
  obtain ⟨B, mem, lift⟩ := exists_scalars (fun l => rep ((𝔱.fr n S).ord 𝔱.𝔫) g (𝔞.ops n l)) (fun l => val (𝔞.ops n l)) I
  obtain ⟨E, m, pr⟩ := pr B fun T m => rep_mem B (Z := ∅) (fun _ => False.elim) (fun a => mem (Sum.inr a) _ (sc a) (by
    have := (h.1 _ a.1.2 a.2 1).1
    rw [one_mul, ThetaCoefficients.val_one h.has, mul_one] at this
    exact this)) T (su T m)
  obtain ⟨q, rfl, eq⟩ := lift E m
  have one := (hθ q).symm.trans (InductionComplexes.proj_pair pr c.cyc c.cocyc)
  rw [c.one, mul_one] at one
  exact H I q pr (eq one) fun M s l u => o M l fun _ e => occurs 𝔞 fx s (fun h => l (sc h)) e u

end ArtinAllFields.EF.Rat.LinkedModules.ModuleLinkage
