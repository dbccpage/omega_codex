import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.NullEndomorphisms
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.EulerFactorCancellation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.StableTowers
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.FibreAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.PolarCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Operators.PoleBlock
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
open CategoryTheory Filter IsLocalRing
open Gal (frob)
open Pat (OO StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing StageRingProduct)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.OperatorCalculus (tens)
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [CommRing A']

section
variable {E : Type*} [Ring E] [Algebra A E]

def nullIdeal₂ (u : A) (Y : ArtinAllFields.OperatorCalculus.Cx A) : Ideal (End Y) := ⟨(torsionNullEndomorphisms u Y).toAddSubmonoid, fun a _ h => (null_mul_mem h a).2⟩

theorem exists_upTo (N : Ideal E) (h : ∀ a ∈ N, ∀ b, a * b ∈ N) (P : Subring E) (al : ∀ r, algebraMap A E r ∈ P) : ∃ K : Subalgebra A E, ∀ a, a ∈ K ↔ ∃ b ∈ P, a - b ∈ N :=
  have : N.IsTwoSided := ⟨fun b m => h _ m b⟩
  ⟨⟨((P.map (Ideal.Quotient.mk N)).comap (Ideal.Quotient.mk N)).toSubsemiring, fun r => ⟨_, al r, rfl⟩⟩, fun _ => exists_congr fun _ => and_congr_right' (eq_comm.trans Ideal.Quotient.eq)⟩

theorem rel_map {K : Subalgebra A E} (σ : E →+* E) {u x : E} (hu : u ∈ K) {N : ℕ} {a h a' h' : ℕ → E} (m : σ (x - ∑ t ∈ .range (N + 1), a t * h t) * u ∈ K) (hx : σ x ∈ K)
    (ha : ∀ t, σ (a t) = a' t) (hh : ∀ t ≤ N, σ (h t) * u = h' t) : ∑ t ∈ .range (N + 1), a' t * h' t ∈ K := by
  refine Set.mem_of_eq_of_mem ?_ (K.sub_mem (K.mul_mem hx hu) m)
  rw [map_sub, sub_mul, sub_sub_cancel, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t l => by rw [map_mul, mul_assoc, ha, hh t (Finset.mem_range_succ_iff.1 l)]

omit [Fact p.Prime] in
theorem mem_hp_of_mem_nul {A' : Type} [Field A'] {Y : ArtinAllFields.OperatorCalculus.Cx A} {Z : ArtinAllFields.OperatorCalculus.Cx A'} {φ : A →+* A'} (un : IsUnit (p : A')) (e : (tens φ).cx.obj Y ≅ Z) {f : Y ⟶ Y} {g} (h : (tens φ).cx.map f ≫ e.hom = e.hom ≫ g)
    (m : f ∈ torsionNullEndomorphisms (p : A) Y) (j) : g.f j ∈ hp Z j := by
  obtain ⟨c, a, b, k⟩ := m j
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at k
  have n := ModuleAnnihilators.NullAt.coeff (f := p ^ c • f) ⟨a, b, k.symm⟩ (tens φ)
  rw [Functor.map_nsmul, e.eq_comp_inv.2 h] at n
  clear h
  generalize (tens φ).cx.obj Y = Y' at e n
  obtain ⟨a, b, k⟩ := n
  refine (Submodule.smul_mem_iff_of_isUnit _ (un.pow c)).1 ⟨e.inv.f _ ≫ a ≫ e.hom.f _, e.inv.f _ ≫ b ≫ e.hom.f _, ?_⟩
  have : e.inv ≫ (p ^ c • (e.hom ≫ g) ≫ e.inv) ≫ e.hom = p ^ c • g := by simp
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← HomologicalComplex.nsmul_f_apply, ← this, HomologicalComplex.comp_f, HomologicalComplex.comp_f, k]
  simp

theorem same_of_hp {Z : ArtinAllFields.OperatorCalculus.Cx A'} {f g : Z ⟶ Z} {j} (h : (f - g).f j ∈ hp Z j) :
    HomologicalComplex.homologyMap f j = HomologicalComplex.homologyMap g j ∧ ∀ c : Vec Z j, c.val f = c.val g := by
  obtain ⟨a, b, e⟩ := h
  refine ⟨sub_eq_zero.1 ((HomologicalComplex.homologyMap_sub ..).symm.trans (ModuleAnnihilators.kills_iff.2 (ModuleAnnihilators.NullAt.kills ⟨a, b, e.symm⟩))), fun c => sub_eq_zero.1 (((ThetaCoefficients.matrixCoeffLinearMap c).map_sub f g).symm.trans ?_)⟩
  rw [ThetaCoefficients.matrixCoeffLinearMap_apply, Vec.val, ← e]
  simpa [c.cyc] using LinearMap.congr_fun c.cocyc (a.hom c.v)
end

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {D : Setting p} {𝔱 : ComplexChoices W D} {𝔷 : ZetaOperatorFamily 𝔱} {n : ℕ} {S T T' : D.K.Lev} {κ : 𝔷.Kind}

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {𝔫 : Sh.Num D.K} (x : StageRingProduct R →+* A) (V : Sh.Tower n 𝔫.K R) (S)

def opR : 𝔫.Ops n S R →+* End ((𝔫.cx S x ⊥).obj V) := (InductionComplexes.opHom S 𝔫 x V).choose
theorem opR_eq (Z) : opR S x V Z = (𝔫.op x ⊥ Z).app V := congrFun (InductionComplexes.opHom S 𝔫 x V).choose_spec Z

def negOn : Ideal (𝔫.Ops n S R) := (nullIdeal₂ (p : A) _).comap (opR S x V)

variable {x V S} {Z Z' : 𝔫.Ops n S R}

theorem mem_negOn : Z ∈ negOn S x V ↔ opR S x V Z ∈ torsionNullEndomorphisms (p : A) _ := .rfl

theorem negOn_mul (h : Z ∈ negOn S x V) (Z') : Z * Z' ∈ negOn S x V := by rw [mem_negOn, RingHom.map_mul]; exact (null_mul_mem (mem_negOn.1 h) _).1

theorem negOn_ae (ae : Sh.FactorsThroughGerm x) (h : ∀ᶠ i in StageUltrafilter₃, Z i = Z' i) : Z - Z' ∈ negOn S x V := by
  rw [mem_negOn, RingHom.map_sub, show opR S x V Z = opR S x V Z' by rw [opR_eq, opR_eq, Sh.Num.op, Sh.patchOp_congr _ _ _ _ _ _ _ ae h]; rfl, sub_self]
  exact zero_mem _

theorem negOn_same {k : Type} [Field k] (h : Z - Z' ∈ negOn S x V) (φ : A →+* k) {x'} (eq : x' = φ.comp x) (ne : (p : k) ≠ 0) (j) :
    ((𝔫.op x' ⊥ Z).app V - (𝔫.op x' ⊥ Z').app V).f j ∈ hp _ j := by
  obtain ⟨e, c⟩ := InductionComplexes.point S 𝔫 x V φ x' eq
  have s := (opR S x' V).map_sub Z Z'
  simp only [opR_eq] at s
  exact mem_hp_of_mem_nul ne.isUnit e ((c (Z - Z')).trans (congrArg _ s)) (by rwa [mem_negOn, opR_eq] at h) j

theorem negOn_noeth [IsNoetherianRing A] (su : Function.Surjective x) (V : Bool → Sh.Tower n 𝔫.K R) (h : ∀ o, Sh.Perf (p : A) ((𝔫.cx S x ⊥).obj (V o)))
    {K : Subalgebra (StageRingProduct R) (𝔫.Ops n S R)} (le : ∀ Z ∈ ⨅ o, negOn S x (V o), Z ∈ K) : IsNoetherian (StageRingProduct R) (_ ⧸ K.toSubmodule) :=
  noeth_quot su h (fun o => ⟨⟨opR S x (V o), (opR S x (V o)).map_add⟩, fun a Z => show opR S x (V o) (fun i => a i • Z i) = x a • opR S x (V o) Z by
    rw [opR_eq, opR_eq, Sh.Num.op, Sh.patchOp_smul]; rfl⟩) fun Z m => le Z (Ideal.mem_iInf.2 m)

theorem jac_sq (nil : ∀ j, IsNilpotent (p : R j)) (𝔪 : Ideal (StageRingProduct R)) (h : 𝔪.IsMaximal) : (p : StageRingProduct R) ∈ 𝔪 :=
  Ideal.mem_sInf.1 (Ideal.mem_jacobson_bot.2 fun y : StageRingProduct R => Pi.isUnit_iff.2 fun i => ((Commute.all _ (y i)).isNilpotent_mul_right (nil i.1)).isUnit_add_one) ⟨bot_le, h⟩

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ]

local instance isCNL_ultrapower : ArtinSoluble.CA.IsCNL (OO Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) from {}

theorem lim_surj : Function.Surjective (Sh.lim Λ) := fun a => by
  obtain ⟨f, rfl⟩ := ArtinSoluble.UltraRing.mk_surjective (A := ArtinSoluble.UltraRing Λ) a
  choose g e using fun j => ArtinSoluble.UltraRing.mk_surjective (f j)
  exact ⟨Sh.red Λ fun i => g i.1 i.2, (Sh.lim_red _ _).trans (congrArg ArtinSoluble.UltraRing.mk (funext e))⟩

theorem Gone.neg {Z : 𝔫.Ops n S (TruncatedStageRing Λ)} (h : Gone Z) {y : Sh.Datum n (StageRingProduct (TruncatedStageRing Λ)) S} {V} {c : ℕ} (fin : 𝔫.IsFin y (p ^ c) V) (ok : y.Ok) (st : EF.Op.BlockPoles.Steady V) :
    Z ∈ negOn S (Sh.lim Λ) ((𝔫.sharp y).obj V) := by
  have ae : Sh.FactorsThroughGerm (Sh.lim Λ) := Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim Λ)
  obtain ⟨r, be⟩ := fin.perf ok ae (.inl rfl)
  rw [mem_negOn, opR_eq]
  refine mem_null_of_rankAt_zero be fun j => ?_
  obtain ⟨d, k⟩ := EF.Op.BlockPoles.far_null fin ok st (.inl rfl) j
  refine ⟨c * d, fun e => ?_⟩
  obtain ⟨m, k⟩ := k e
  rw [pow_mul, ← Nat.cast_pow]
  refine k Z ((h e _ (NeZero.ne (p ^ m))).mono fun i f φ => AdicMatrixCoefficients.isFar_of (f φ)) _ _ _ _ ae fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ?_
  exact Set.mem_of_eq_of_mem (Sh.lim_red Λ fun _ => a) (ArtinSoluble.UltraRing.mk_mem_pow.2 (.of_forall fun _ => ArtinSoluble.UltraRing.mk_mem_pow.2 (.of_forall fun _ => ha)))

structure Ample (K : Subalgebra (StageRingProduct (TruncatedStageRing Λ)) (𝔫.Ops n S (TruncatedStageRing Λ))) : Prop where
  noeth : IsNoetherian (StageRingProduct (TruncatedStageRing Λ)) (_ ⧸ K.toSubmodule)
  hecke : ∀ v i, 𝔫.hecke n S _ v i ∈ K
  ae : ∀ Z Z' : 𝔫.Ops n S (TruncatedStageRing Λ), (∀ᶠ i in StageUltrafilter₃, Z i = Z' i) → Z - Z' ∈ K
  gone : ∀ Z Z', Gone Z → Z * Z' ∈ K

theorem Ample.cancel {K : Subalgebra (StageRingProduct (TruncatedStageRing Λ)) (𝔫.Ops n S (TruncatedStageRing Λ))} (h : Ample K) (nil : ∀ j, IsNilpotent (p : TruncatedStageRing Λ j)) {w} (nw : w ∉ S.primes) {φ : T.LevelClassGroup} (inf : ¬ IsOfFinOrder φ)
    (s : Bool) (a₀ a : OpenSubgroup T.LevelClassGroup → T.LevelClassGroup → 𝔫.Ops n S (TruncatedStageRing Λ)) (eq : ∀ U g, cond s flips (.id _) (a₀ U g) = a U g)
    (add : ∀ (U V : OpenSubgroup T.LevelClassGroup) (s : Finset (T.LevelClassGroup ⧸ U.toSubgroup)) (g : T.LevelClassGroup), (∀ x : T.LevelClassGroup, ↑x ∈ s ↔ (x : T.LevelClassGroup ⧸ V.toSubgroup) = g) → ∀ᶠ i in StageUltrafilter₃, a V g i = ∑ x ∈ s, a U x.out i)
    (rel : ∀ U g, ∃ Z, Gone (Z - ∑ t ∈ .range (n + 1), a₀ U (g / φ ^ t) * 𝔫.hecke n S _ w t) ∧ cond s flips (.id _) Z ∈ K) : ∀ U g, a U g ∈ K := by
  refine mem_of_euler (N := n) inf (jac_sq nil) h.noeth a (fun U V s g e => h.ae _ _ (by simpa only [Finset.sum_apply] using add U V s g e)) (h.hecke w)
    (fun Z => h.ae _ _ (MC.Th.ae fun j => (𝔫.mem_lev S w).mono fun m d => ?_)) s fun U g => ?_
  · rw [Pi.mul_apply, Sh.Num.hecke, MC.OperatorDuality.hecke_zero (𝔫.isLev S _) (mt d.1 nw), mul_one]
  obtain ⟨Z, go, m⟩ := rel U g
  cases s
  · exact rel_map (.id _) K.one_mem (h.gone _ _ go) m (fun _ => eq _ _) fun _ _ => mul_one _
  · exact rel_map flips (h.hecke w n) (h.gone _ _ (go.flip nil)) m (fun _ => eq _ _) fun t l => funext fun i => Sh.Oper.flip_hecke (𝔫.isLev S _) (nil _) _ l

theorem exists_ample {y : Sh.Datum n (StageRingProduct (TruncatedStageRing Λ)) S} (ok : y.Ok) (V : Bool → _) (fin : ∀ o, EF.Op.BlockPoles.Steady (V o) ∧ ∃ c, 𝔫.IsFin y (p ^ c) (V o)) (P : Subring (𝔫.Ops n S (TruncatedStageRing Λ)))
    (sc : ∀ a : StageRingProduct (TruncatedStageRing Λ), (fun i => a i • 1) ∈ P) (hk : ∀ v i, 𝔫.hecke n S _ v i ∈ P) :
    ∃ K, Ample K ∧ (∀ Z ∈ P, Z ∈ K) ∧ ∀ s, (∀ Z ∈ s, Z ∈ K) → ∀ Z ∈ Subring.closure s, ∃ Z' ∈ P, ∀ o, Z - Z' ∈ negOn S (Sh.lim Λ) ((𝔫.sharp y).obj (V o)) := by
  have ae : Sh.FactorsThroughGerm (Sh.lim Λ) := Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim Λ)
  choose st c fin using fin
  obtain ⟨K, mem⟩ := exists_upTo (A := StageRingProduct (TruncatedStageRing Λ)) (⨅ o, negOn S (Sh.lim Λ) ((𝔫.sharp y).obj (V o))) (fun _ m _ => Ideal.mem_iInf.2 fun o => negOn_mul (Ideal.mem_iInf.1 m o) _) P
    fun a => Set.mem_of_eq_of_mem (Algebra.algebraMap_eq_smul_one a) (sc a)
  have a (Z) (m : Z ∈ P) : Z ∈ K := (mem Z).2 ⟨Z, m, by rw [sub_self]; exact zero_mem _⟩
  have b (Z) (m : Z ∈ ⨅ o, negOn S (Sh.lim Λ) ((𝔫.sharp y).obj (V o))) : Z ∈ K := (mem Z).2 ⟨0, zero_mem _, by rwa [sub_zero]⟩
  exact ⟨K, ⟨negOn_noeth lim_surj _ (fun o => (fin o).perf ok ae (.inl rfl)) b, fun v i => a _ (hk v i), fun _ _ e => b _ (Ideal.mem_iInf.2 fun _ => negOn_ae ae e),
    fun _ _ g => b _ (Ideal.mem_iInf.2 fun o => negOn_mul (g.neg (fin o) ok (st o)) _)⟩, a,
    fun s l Z m => ((mem Z).1 ((Subring.closure_le (t := K.toSubring)).2 l m)).imp fun _ => And.imp_right Ideal.mem_iInf.1⟩
end

theorem Ample.step {K : Subalgebra (StageRingProduct (TruncatedStageRing (𝔱.fr n S).Λ)) ((𝔱.fr n S).Ops 𝔱.𝔫)} (h : Ample K) (dp : S.IsDeep) (l : 𝔷.X κ ⊔ S ≤ T) (d : T.DeepLE T') {w} (nw : w ∉ T.primes)
    (ins : T'.primes = insert w T.primes) (inf : ¬ IsOfFinOrder (T.toCl (frob w))) {k} (m : ∀ U g, 𝔷.op n S (κ, ⟨T', U, g, k⟩) ∈ K) : ∀ U g, 𝔷.op n S (κ, ⟨T, U, g, k⟩) ∈ K := by
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp
  have eq (c) : cond κ.2 flips (.id _) (𝔷.op₀ n S c κ.1) = 𝔷.op n S (κ, c) := by obtain ⟨o, _ | _⟩ := κ <;> rfl
  have one : D.K.ε (frob w) = 1 := (d.deep _ (T'.mem_primes.1 (ins ▸ Finset.mem_insert_self _ _)) (mt T.mem_primes.2 nw)).2 ⟨(Gal.isFrob_frob w).mem_D, (frob w).2⟩
  refine h.cancel (fun j => (ok.ring j).nil) (w := w) (fun m => nw (MC.Th.le_iff.1 (le_sup_right.trans l) m)) inf κ.2 (fun U g => 𝔷.op₀ n S ⟨T, U, g, k⟩ κ.1) _ (fun _ _ => eq _)
    (fun U V s g => AdicMatrixCoefficients.op_sum ok l U V s g k) fun U g => ?_
  obtain ⟨c, rfl⟩ : ∃ c, MC.Th.low d.le c = g := by
    obtain ⟨x, rfl⟩ : ∃ x, T.toCl x = g := QuotientGroup.mk_surjective g
    exact ⟨_, MC.Th.low_toCl d.le x⟩
  exact ⟨_, gone_euler l d.le nw ins one U c k, by rw [eq]; exact m _ _⟩

omit [Algebra (Witt p) W] in
theorem notBad_of {b} {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)} (dp : S.IsDeep) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S))) (_ : 𝔭.IsPrime) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔭)
    {Z Z' : Set ((𝔱.fr n S).Ops 𝔱.𝔫)} (h : 𝔱.NotBad n b S Z 𝔶 𝔭) (H : ∀ K, Ample K → (∀ X ∈ Z', X ∈ K) → ∀ X ∈ Z, X ∈ K) : 𝔱.NotBad n b S Z' 𝔶 𝔭 := by
  obtain ⟨K, am, le, ex⟩ := exists_ample (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp) (fun o => (Test.of o).tower n b S 𝔱) (fun o => AdicMatrixCoefficients.steady 𝔱 n b dp _) ((𝔱.fr n S).polys Z')
    (fun a => Subring.subset_closure (.inr (.inr ⟨a, rfl⟩))) fun v i => Subring.subset_closure (.inr (.inl ⟨v, i, rfl⟩))
  obtain ⟨X, m, th, z⟩ := h
  obtain ⟨X', m', ng⟩ := ex _ (fun X m => Or.elim m (H K am (fun X m => le X (Subring.subset_closure (.inl m))) X) fun m => le X (Subring.subset_closure (.inr m))) X m
  have same {J : Ideal (𝕋 (OO W) D.K n)} (_ : J.IsPrime) (ch : (p : 𝕋 (OO W) D.K n) ∉ J) (o τ) (e : (Test.of o).tower n b S 𝔱 = τ) (j) :
      ((𝔱.fr n S).op τ (gen J) X - (𝔱.fr n S).op τ (gen J) X').f j ∈ hp _ j :=
    negOn_same (e ▸ ng o) ((gen J).comp (𝔱.fr n S).ι) (x' := (gen J).comp (𝔱.fr n S).x) rfl (by rwa [← map_natCast (gen J), Ne, ThetaCoefficients.gen_eq_zero]) j
  obtain ⟨q, cp, _, -, -, c, -, hc⟩ := line
  refine ⟨X', m', ?_, fun j => (same_of_hp (same (J := hecke 𝔭) inferInstance (by rwa [Ideal.mem_comap, map_natCast]) false (𝔱.comp n b S) rfl j)).1.symm.trans (z j)⟩
  have := (same_of_hp (same q cp true ((𝔱.fr n S).ord 𝔱.𝔫) rfl _)).2 c
  rw [hc, hc] at this
  unfold Frame.ThU Frame.Th at th ⊢
  rwa [← this]

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
