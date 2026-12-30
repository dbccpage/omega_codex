import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.TowerAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S} {o o' : Bool}
  {P P' P'' : Ideal (Pol (𝕋 (OO W) D.K n) 𝔞.L)} {M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L}
namespace TowerConstituents
open HomologicalComplex in
theorem sub_of_vec {k V L : Type} {E : Type*} [Ring E] [Field k] [AddCommGroup V] [Module k V] {Y : ArtinAllFields.OperatorCalculus.Cx k} {j} (c : Vec Y j) (f : E →+* End Y) (θ : E →+* k)
    (h : ∀ T, c.val (f T) = θ T) (e : k ≃ₗ[k] V) {op} {ρ : L → Module.End k V} (hρ : ∀ l, ∃ T, op l = f T ∧ ρ l = θ T • 1) : Sub Y op ρ := by
  obtain ⟨x, m, k⟩ := exists_pair c.cyc c.cocyc
  have one : m x = 1 := by simpa [c.one] using k (𝟙 _)
  obtain ⟨N, hN⟩ : ∃ N : Submodule _ (Y.homology j), ∀ y, y ∈ N ↔ ∀ T, m ((homologyMap (f T) j).hom y) = θ T * m y :=
    ⟨⨅ T, LinearMap.eqLocus (m ∘ₗ (homologyMap (f T) j).hom) (θ T • m), fun _ => Submodule.mem_iInf _⟩
  refine ⟨j, N, e.toLinearMap ∘ₗ m, eq_top_iff.2 fun v _ => ⟨e.symm v • x, N.smul_mem _ ((hN _).2 fun T => by rw [k, one, mul_one]; exact h T), ?_⟩, fun l y hy => ?_⟩
  · rw [LinearMap.comp_apply, m.map_smul, one]; simp
  obtain ⟨T, a, b⟩ := hρ l
  rw [hN] at hy ⊢
  rw [a, b, LinearMap.comp_apply, hy]
  refine ⟨fun U => ?_, e.map_smul _ _⟩
  have := hy (U * T)
  rwa [map_mul, map_mul, End.mul_def, homologyMap_comp, mul_assoc] at this

theorem data_δ (v g i) : data (OO W) D.K n ((uT _ _ n).δ v g i) = (uS _ _ n).δ v g i := congrArg (·.δ v g i) (map_data (O := OO W) (F := D.K) (n := n))

theorem rel₀_le : rel₀ (OO W) n S ≤ hecke (Cond.all (OO W) n {} S) := by
  let f := Ideal.Quotient.mkₐ (OO W) (sols (OO W) n S)
  have l : IsLocalHom f := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk (sols (OO W) n S)) Ideal.Quotient.mk_surjective).1⟩
  have : IsLocalHom (f.comp (data (OO W) D.K n)) := ⟨fun _ u => .of_map (data (OO W) D.K n) _ (l.1 _ u)⟩
  have s := (sols_le_ker (S := S) f).1 fun _ => Ideal.Quotient.eq_zero_iff_mem.2
  have η (v i) : data (OO W) D.K n ((uT _ _ n).η v i) = (uS _ _ n).η v i := congrArg (·.η v i) (map_data (O := OO W) (F := D.K) (n := n))
  refine ((rel₀_le_ker (f.comp (data (OO W) D.K n))).2 ?_).trans fun _ z => Ideal.mem_comap.2 (Ideal.mem_sup_left (Ideal.Quotient.eq_zero_iff_mem.1 z))
  simp only [AlgHom.comp_apply, data_δ, η]
  exact ⟨s.chr, fun v h => congrFun (s.η_zero v h)⟩

theorem all_le_iff {wt Z} : Cond.all (OO W) n { wt, zero := Z } S ≤ 𝔭 ↔
    Cond.all (OO W) n {} S ≤ 𝔭 ∧ relWt (OO W) n { wt } ≤ hecke 𝔭 ∧ ∀ j : Fin n, j.1 ∈ Z → (uS (OO W) D.K n).t j ∈ 𝔭 := by
  have e (v : WildPrime D.K) (g : Dec v.1) (i h) : (uT (OO W) D.K n).δ v g i - epow (OO W) g.1 h ∈ hecke 𝔭 ↔ (uS (OO W) D.K n).δ v g i - epow (OO W) g.1 h ∈ 𝔭 := by
    rw [Ideal.mem_comap, map_sub, data_δ, show data (OO W) D.K n (epow (OO W) g.1 h) = epow (OO W) g.1 h from AlgHom.commutes _ _]
  have m {𝔠 : Cond D.K} (h : 𝔠.all (OO W) n S ≤ 𝔭) {r} (k : 𝔠.Eqn (OO W) (uS (OO W) D.K n).toLoc r) : r ∈ 𝔭 := h (Ideal.mem_sup_right k.mem)
  refine ⟨fun h => ⟨sup_le (le_sup_left.trans h) (Ideal.span_le.2 fun r k => m h ?_), Ideal.span_le.2 ?_, fun j k => m h (.zero j k)⟩,
    fun ⟨h, w, t⟩ => sup_le (le_sup_left.trans h) (Ideal.span_le.2 fun r k => ?_)⟩
  · cases k with
    | w => exact .w
    | tri v g i j h => exact .tri v g i j h
    | chr v g i => exact .chr v g i
    | tors v g j h => exact .tors v g j h
    | cut v g i j h => exact .cut v g i j h
    | wt _ _ _ _ h | zero _ h | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => cases h
  · rintro _ ⟨v, g, i, k, a, c, rfl⟩; exact (e ..).2 (m h (.wt v g i k a c))
  · cases k with
    | w => exact m h .w
    | tri v g i j k => exact m h (.tri v g i j k)
    | chr v g i => exact m h (.chr v g i)
    | tors v g j k => exact m h (.tors v g j k)
    | cut v g i j k => exact m h (.cut v g i j k)
    | wt v g i k a c => exact (e ..).1 (w (Ideal.subset_span ⟨v, g, i, k, a, c, rfl⟩))
    | zero j k => exact t j k
    | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => cases h

theorem fixed_le (h : (blk D b).all _ n S ≤ 𝔭) : fixed (OO W) n b S ≤ hecke 𝔭 := by
  have k := all_le_iff.1 h
  have w : data (OO W) D.K n (uT _ _ n).w = (uS _ _ n).w := congrArg (·.w) (map_data (O := OO W) (F := D.K) (n := n))
  refine sup_le (sup_le (rel₀_le.trans (Ideal.comap_mono k.1)) k.2.1) ?_
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, w]; exact h (Ideal.mem_sup_right (Cond.Eqn.mem .w))

variable (r : Ready 𝔱 A 𝔶 S)
include r

theorem at_blk (b) : (blk D b).At 𝔶 := r.unob.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

theorem sheet_le {𝔠 : Cond D.K} (a : 𝔠.At 𝔶) : Cond.locus {} 𝔶 S ≤ 𝔠.locus 𝔶 S := by
  refine locus_mono (Ideal.span_mono fun _ k => ?_) le_rfl r.unob r.unob std.valid a
  cases k with
  | w => exact .w
  | tri v g i j h => exact .tri v g i j h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | cut v g i j h => obtain ⟨_, ⟨⟩, _⟩ := h
  | wt _ _ _ _ h | zero _ h | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => cases h

theorem nice_sheet (N : Nice ((blk D b).locus 𝔶 S) 𝔮 𝔶) : Nice (Cond.locus {} 𝔶 S) 𝔮 𝔶 := { N with ge := (sheet_le r (at_blk r b)).trans N.ge }

theorem exists_gen : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (s : 𝒰 (OO W) D.K n →+* K), RingHom.ker s = Cond.locus {} 𝔶 S :=
  have := (nice r).prime
  ⟨FractionRing (_ ⧸ Cond.locus {} 𝔶 S), inferInstance, charZero_gen (r.unob.p_mem (r.unob.at_of_std std)).1, gen _, ker_gen _⟩

theorem ops_mem (l) : 𝔞.ops n l ∈ (𝔱.fr n S).polys (𝔞.set n) := Subring.subset_closure (by cases l; exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, _, rfl⟩)])

variable (𝔞) in
theorem exists_theta {K : Type} [Field K] (s : _ →+* K) (k : RingHom.ker s = Cond.locus {} 𝔶 S) : ∃ (v : _) (θ : (𝔱.fr n S).polys (𝔞.set n) →+* K),
    (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) (s.comp (data (OO W) D.K n).toRingHom) v ∧ (∀ T, θ T = v T.1) ∧
    (∀ l, v (𝔞.ops n l) = Sum.elim (𝔞.val 𝔶 s) (fun a : HIx S => s (data _ _ n ((uT _ _ n).rev a.1.1 a.2))) l) ∧
    ∀ T a c, s c * v T = s a → (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) T a c := by
  have := (nice r).prime
  obtain ⟨φ, e⟩ : ∃ φ : _ →+* K, ∀ a, φ (gen (hecke (Cond.locus {} 𝔶 S)) a) = s (data _ _ n a) :=
    have i := RingHom.lift_injective_of_ker_le_ideal (hecke (Cond.locus {} 𝔶 S)) (f := s.comp (data (OO W) D.K n).toRingHom) (fun _ h => k.ge h) fun _ h => k.le h
    ⟨IsFractionRing.lift i, fun _ => IsFractionRing.lift_algebraMap i _⟩
  obtain ⟨θ, hθ⟩ := r.line.exists_hom (Z := 𝔞.set n) (Set.forall_mem_range.2 (𝔞.letter n))
  obtain ⟨_, -, on⟩ := r.line.line
  have has := on.has.map φ
  rw [show φ.comp (gen _) = s.comp (data (OO W) D.K n).toRingHom from RingHom.ext e] at has
  have th {T : (𝔱.fr n S).Ops 𝔱.𝔫} {a c} (h : (𝔱.fr n S).Th (hecke (Cond.locus {} 𝔶 S)) T a c) : s (data _ _ n c) * φ ((𝔱.fr n S).theta _ T) = s (data _ _ n a) := by
    rw [← e, ← e, ← map_mul, h]
  refine ⟨_, φ.comp θ, has, fun T => congrArg φ (hθ T), ?_, fun T a c h a' c' h' => k.le ?_⟩
  · rintro (l | l)
    · obtain ⟨a, c, m, h⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l))
      exact mul_left_cancel₀ (fun z => m (k.le z)) ((th h).trans ((fine { nice r with ge := le_rfl } k.ge k.le).spec r (thU h)).symm)
    · have := (has.1 _ l.1.2 l.2 1).1
      rwa [one_mul, ThetaCoefficients.val_one has, mul_one] at this
  · rw [RingHom.sub_mem_ker_iff, map_mul, map_mul, ← th h', ← h, Function.comp]; ring

end TowerConstituents
open TowerConstituents
namespace LevelAlphabet

theorem centre_P : centre (𝔞.P 𝔶 𝔭) = hecke 𝔭 := by rw [LevelAlphabet.P, centre_char, ← RingHom.comap_ker, ker_gen]; rfl

theorem exists_ann (dp : S.IsDeep) (𝔞 : LevelAlphabet 𝔱 S) (o n b) : ∃ N : Ideal (Pol (𝕋 (OO W) D.K n) 𝔞.L), N.IsTwoSided ∧ Module.Finite (𝕋 (OO W) D.K n) (_ ⧸ N) ∧
    IsNoetherianRing (_ ⧸ centre N) ∧ ∀ M, 𝔞.Occurs o b M ↔ M.Simple ∧ N ≤ M.ker := by
  obtain ⟨m⟩ := model 𝔱 dp o n b
  obtain ⟨N, t, f, c, h⟩ := m.exists_ann 𝔞 (I := fixed (OO W) n b S) (le_sup_of_le_left le_sup_left)
  exact ⟨N, t, f, c, fun M => ⟨fun ⟨s, a, c⟩ => ⟨s, (h M s).1 ⟨a, c⟩⟩, fun ⟨s, l⟩ => ⟨s, ((h M s).2 l).1, ((h M s).2 l).2⟩⟩⟩

theorem Con.occurs (dp : S.IsDeep) (h : 𝔞.Con o b P) (s : M.Simple) (l : P ≤ M.ker) : 𝔞.Occurs o b M := by
  obtain ⟨N, -, -, -, e⟩ := 𝔞.exists_ann dp o n b
  obtain ⟨M', h, rfl⟩ := h
  exact (e M).2 ⟨s, ((e _).1 h).2.trans l⟩

theorem Con.noeth (dp : S.IsDeep) (h : 𝔞.Con o b P) : IsNoetherianRing (_ ⧸ centre P) := by
  obtain ⟨N, -, -, c, e⟩ := 𝔞.exists_ann dp o n b
  obtain ⟨M', h, rfl⟩ := h
  exact FlaggedLoci.noeth (Ideal.comap_mono ((e _).1 h).2) c

theorem Con.krull (dp : S.IsDeep) (h : 𝔞.Con o b P) (h' : 𝔞.Con o b P') (h'' : 𝔞.Con o b P'') (l : P < P') (l' : P' < P'') {t} (ht : t ∈ centre P'') :
    ∃ P₁, 𝔞.Con o b P₁ ∧ P ≤ P₁ ∧ P₁ < P'' ∧ t ∈ centre P₁ := by
  obtain ⟨N, -, f, -, e⟩ := 𝔞.exists_ann dp o n b
  obtain ⟨⟨M, a, rfl⟩, ⟨M', a', rfl⟩, M'', a'', rfl⟩ := And.intro h (And.intro h' h'')
  have := h.noeth dp
  have := Module.Finite.of_surjective ((Submodule.factor ((e _).1 a).2).restrictScalars (𝕋 (OO W) D.K n)) (Submodule.factor_surjective ((e _).1 a).2)
  obtain ⟨M₁, s, l, l', z⟩ := GeometricPointModule.krull' a.1 a'.1 a''.1 l l' ((centre_ker _).le ht)
  exact ⟨_, ⟨M₁, h.occurs dp s l, rfl⟩, l, l', (centre_ker _).ge z⟩

variable (r : Ready 𝔱 A 𝔶 S)
include r

theorem val_spec {R : Type} [CommRing R] (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) (s : 𝒰 (OO W) D.K n →+* R) (k : Cond.locus {} 𝔶 S ≤ RingHom.ker s)
    (u : ∀ a ∉ 𝔭, IsUnit (s a)) {l a c} (h : (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l) a c) : s c * 𝔞.val 𝔶 s l = s a := Fine.spec r ⟨k, 𝔭, N, u⟩ h

theorem P_mono (N : Nice (Cond.locus {} 𝔶 S) 𝔮 𝔶) (w : Btw (Cond.locus {} 𝔶 S) 𝔭 𝔮) : 𝔞.P 𝔶 𝔭 ≤ 𝔞.P 𝔶 𝔮 :=
  have := N.prime; have := w.prime
  kerOf_le r N (w.ge.trans (ker_gen _).ge) ((ker_gen _).le.trans (w.le.trans (ker_gen _).ge)) (ker_gen _).le

theorem Alone.eq (inn : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶) (h : 𝔞.Alone 𝔶 b 𝔭) (c : 𝔞.Con true b P) (l : P ≤ 𝔞.P 𝔶 𝔭) :
    ∃ 𝔮, Btw ((blk D b).locus 𝔶 S) 𝔮 𝔭 ∧ P = 𝔞.P 𝔶 𝔮 := by
  replace h := h P c l
  obtain ⟨M, o, rfl⟩ := c
  have := TowerConstituents.noeth r
  have i : Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 := { inn with toNice := nice_sheet r inn.toNice }
  obtain ⟨𝔮, q, ge, le, e⟩ := (i.smooth r.base r.level r.unob (r.unob.at_of_std std) rfl).2.goingDown (RingHom.ker_isPrime M.g)
    (centre_P.ge.trans ((Ideal.comap_mono h).trans (centre_ker M).le)) ((centre_ker M).ge.trans ((Ideal.comap_mono l).trans centre_P.le))
  refine ⟨𝔮, ⟨q, (r.unob.sat_eq (at_blk r b) inn.toNice).ge.trans (sat_le q (all_le_iff.2 ⟨(nice r).ge.trans ge,
    ((le_sup_of_le_left le_sup_right).trans o.ker).trans e.ge, fun _ h => h.elim⟩) le), le⟩, ?_⟩
  refine IsFractionSpecialization.kerOf_eq (f := (algebraMap M.k (Module.End M.k M.V)).comp M.g) (f' := (gen 𝔮).comp (data (OO W) D.K n).toRingHom) .of (fun l => ?_) ?_
    fun c ne => (IsUnit.mk0 (M.g c) ((map_ne_zero (algebraMap M.k (Module.End M.k M.V))).1 ne)).map (algebraMap M.k _)
  · obtain ⟨a, c, m, t, k⟩ := exists_frac r i h l
    exact ⟨a, c, fun z => m (le ((ker_gen 𝔮).le z)), Algebra.commutes (M.g c), k, (fine i.toNice (ge.trans (ker_gen _).ge) ((ker_gen _).le.trans le)).spec r t⟩
  · rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), ← RingHom.comap_ker, ker_gen]; exact e.symm

theorem Alone.le (inn : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶) (h : 𝔞.Alone 𝔶 b 𝔭) (c : 𝔞.Con true b P) (l : P ≤ 𝔞.P 𝔶 𝔭) : 𝔞.P 𝔶 ((blk D b).locus 𝔶 S) ≤ P := by
  obtain ⟨𝔮, w, rfl⟩ := h.eq r inn c l
  have := w.prime; have := (r.unob.nice (at_blk r b)).prime
  exact kerOf_le r (nice_sheet r inn.toNice) ((sheet_le r (at_blk r b)).trans (ker_gen _).ge) ((ker_gen _).le.trans (w.ge.trans (ker_gen _).ge)) ((ker_gen _).le.trans w.le)

set_option maxHeartbeats 600000 in
theorem occurs_of_le (N : Nice (Cond.locus {} 𝔶 S) 𝔮 𝔶) (g : (blk D b).all _ n S ≤ 𝔮) (s : M.Simple) (l : 𝔞.P 𝔶 𝔮 ≤ M.ker) : 𝔞.Occurs true b M := by
  have q := (nice r).prime
  obtain ⟨K, _, _, σ, hσ⟩ := exists_gen r
  obtain ⟨v, θ, has, hθ, hv, -⟩ := exists_theta 𝔞 r σ hσ
  obtain ⟨M₀, φ, eg, eρ, s₀, ⟨e⟩⟩ := exists_char (σ.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 σ)
  have k : M₀.ker ≤ 𝔞.P 𝔶 𝔮 := by rw [GeometricPointModule.ker, eg, eρ, kerOf_char, kerOf_eq r { nice r with ge := le_rfl } hσ]; exact P_mono r N ⟨q, le_rfl, N.ge⟩
  obtain ⟨m⟩ := model 𝔱 (deep r) true n b
  refine ⟨s, (fixed_le g).trans (centre_P.ge.trans ((Ideal.comap_mono l).trans (centre_ker M).le)), (m.sub_iff s).2 fun f z => l (k ((m.sub_iff s₀).1 ?_ f z))⟩
  replace has := has.map φ
  rw [← eg] at has
  obtain ⟨-, c, hc⟩ := has
  obtain ⟨F, hF⟩ := (𝔱.fr n S).exists_opHom ((𝔱.fr n S).ord 𝔱.𝔫) M₀.g
  refine sub_of_vec c (F.comp (Subring.subtype _)) (φ.comp θ) (fun T => by rw [RingHom.comp_apply, RingHom.comp_apply, hF, hθ]; exact hc _) e
    fun l => ⟨⟨_, ops_mem r l⟩, (congrFun hF _).symm, ?_⟩
  rw [RingHom.comp_apply, hθ, hv, GeometricPointModule.full, eg, eρ]
  cases l <;> rfl

variable (N : Nice ((blk D b).locus 𝔶 S) 𝔮 𝔶) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔮)
include N ch

theorem con_P : 𝔞.Con true b (𝔞.P 𝔶 𝔮) := by
  have := N.prime; have := charZero_gen ch
  obtain ⟨M, φ, eg, eρ, s, -⟩ := exists_char ((gen 𝔮).comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 (gen 𝔮))
  have k : M.ker = 𝔞.P 𝔶 𝔮 := by rw [GeometricPointModule.ker, eg, eρ, kerOf_char]; rfl
  exact ⟨M, occurs_of_le r (nice_sheet r N) ((r.unob.nice (at_blk r b)).ge.trans N.ge) s k.ge, k⟩

theorem Bad.mono (w : Btw ((blk D b).all (OO W) n S) 𝔭 𝔮) (h : 𝔞.Bad 𝔶 b 𝔭) : 𝔞.Bad 𝔶 b 𝔮 :=
  have ⟨M, o, e⟩ := con_P (𝔞 := 𝔞) r N ch
  ⟨M, Con.occurs (deep r) h o.1 ((P_mono r (nice_sheet r N)
    ⟨w.prime, (sheet_le r (at_blk r b)).trans ((r.unob.sat_eq (at_blk r b) N).ge.trans (sat_le w.prime w.ge w.le)), w.le⟩).trans e.ge), e⟩

set_option maxHeartbeats 600000 in
theorem misses (g : ¬ 𝔞.Bad 𝔶 b 𝔮) : (𝔱.fr n S).Misses (𝔞.set n) (𝔱.comp n b S) (Cond.locus {} 𝔶 S) 𝔮 := by
  have := N.prime; have := (nice r).prime
  have := charZero_gen (J := hecke 𝔮) (by rwa [Ideal.mem_comap, map_natCast])
  obtain ⟨M, o, e⟩ := con_P (𝔞 := 𝔞) r N ch
  obtain ⟨m⟩ : Nonempty (Model (𝔱.fr n S) (𝔱.comp n b S)) := model 𝔱 (deep r) false n b
  obtain ⟨f, z, ne⟩ := not_forall₂.1 ((m.sub_iff o.1).not.1 fun h => g ⟨M, ⟨o.1, o.2, h⟩, e⟩)
  obtain ⟨k, z⟩ := nil_fibre m.perf m.bd z ((gen (hecke 𝔮)).comp (𝔱.fr n S).ι) (by rw [map_natCast]; exact NeZero.ne _)
  replace ne : push n 𝔞 (f ^ k) ∉ 𝔞.P 𝔶 𝔮 := fun h => ne (e.ge (eq_zero_of_pow_eq_zero (n := k) (by rwa [← RingHom.map_pow, ← RingHom.map_pow])))
  rw [← RingHom.map_pow] at z
  obtain ⟨K, _, _, σ, hσ⟩ := exists_gen r
  obtain ⟨v, θ, has, hθ, hv, th⟩ := exists_theta 𝔞 r σ hσ
  have up (f) : ∃ T : (𝔱.fr n S).polys (𝔞.set n), m.op T = ev (.id (OO (𝔱.fr n S).Λ)) (fun l => m.op (𝔞.ops n l)) f ∧
      θ T = ev (σ.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 σ) (push n 𝔞 f) := by
    induction f using ind with
    | C a =>
      obtain ⟨a, rfl⟩ : ∃ x, Sh.lim (𝔱.fr n S).Λ x = a := (Sh.Tot.isLim (𝔱.fr n S).Λ).1 a
      refine ⟨⟨fun i => a i • 1, Subring.subset_closure (.inr (.inr ⟨a, rfl⟩))⟩, ?_, ?_⟩
      · rw [ev_C, m.smul, RingHom.map_one]; rfl
      · rw [push, toPol, ev_C, ev_C, hθ]
        refine (ThetaCoefficients.val_smul has a (T := 1) fun _ => rfl).trans ?_
        rw [ThetaCoefficients.val_one has, mul_one]; rfl
    | X l =>
      refine ⟨⟨_, ops_mem r l⟩, by rw [ev_X], ?_⟩
      rw [push, toPol, ev_X, hθ, hv]
      cases l
      · rw [Sum.elim_inl, Sum.elim_inl, ev_X]
      · rw [Sum.elim_inr, Sum.elim_inr, ev_C]; rfl
    | add _ _ a c => obtain ⟨⟨T, a, a'⟩, U, c, c'⟩ := And.intro a c; exact ⟨T + U, by simp only [Subring.coe_add, RingHom.map_add, a, a', c, c', and_self]⟩
    | mul _ _ a c => obtain ⟨⟨T, a, a'⟩, U, c, c'⟩ := And.intro a c; exact ⟨T * U, by simp only [Subring.coe_mul, RingHom.map_mul, a, a', c, c', and_self]⟩
  obtain ⟨T, e₁, e₂⟩ := up (f ^ k)
  have N' := nice_sheet r N
  obtain ⟨a, c, c0, -, h, h'⟩ := IsFractionSpecialization.ev (g := σ.comp (data (OO W) D.K n).toRingHom) (s := (gen 𝔮).comp (data (OO W) D.K n).toRingHom)
    (f := σ) (f' := gen 𝔮) (fun _ => .of _)
    (val_specialization_of_ker_le (𝔞 := 𝔞) (s := σ) (s' := gen 𝔮) r N' (.id _) hσ.ge (hσ.le.trans (N'.ge.trans (ker_gen _).ge)) (ker_gen _).le) (push n 𝔞 (f ^ k))
  obtain ⟨i, hi⟩ := m.iso (gen (hecke 𝔮))
  refine ⟨T, T.2, ⟨a, fun m => mul_ne_zero c0 ne (h'.trans ((ker_gen _).ge m)), c, fun m => c0 ((ker_gen _).ge m), th _ _ _ (by rw [← hθ, e₂]; exact h)⟩, fun j => ?_⟩
  rw [← (Iso.inv_comp_eq i).2 (hi T), HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, e₁, z, Limits.zero_comp, Limits.comp_zero]

omit N ch

theorem theta_fraction_restrict_block_locus (inn : Inner ((blk D b).locus 𝔶 S) 𝔮 𝔶) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S))) {X a c} (m : X ∈ (𝔱.fr n S).polys (𝔞.set n))
    (h : (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) X a c) : (𝔱.fr n S).ThU ((blk D b).locus 𝔶 S) X a c := fun a' c' h' => by
  have := TowerConstituents.noeth r
  have i : Inner (Cond.locus {} 𝔶 S) 𝔮 𝔶 := { inn with toNice := nice_sheet r inn.toNice }
  have ge := sheet_le r (at_blk r b)
  have Z : ∀ X ∈ 𝔞.set n, _ := Set.forall_mem_range.2 (𝔞.letter n)
  obtain ⟨a₁, c₁, ne, e⟩ := r.line.defAt (deep r) (nice r).prime (nice r).ge Z (i.smooth r.base r.level r.unob (r.unob.at_of_std std) rfl).1 m
  have k := thU (r.line.th_mono (deep r) (nice r).prime (nice r).ge Z line (Ideal.comap_mono ge) m e) _ _ h'
  refine ((r.unob.nice (at_blk r b)).prime.mem_or_mem (x := data _ _ n c₁) ?_).resolve_left fun z => ne (inn.ge z)
  convert add_mem (Ideal.mul_mem_left _ (data _ _ n c') (ge (h _ _ e))) (Ideal.mul_mem_left _ c k) using 1; ring

theorem notBad (inn : Inner ((blk D b).locus 𝔶 S) 𝔮 𝔶) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S))) (g : ¬ 𝔞.Bad 𝔶 b 𝔮) : 𝔱.NotBad n b S (𝔞.set n) 𝔶 𝔮 :=
  have ⟨X, m, ⟨a, ha, c, hc, h⟩, z⟩ := misses r inn.toNice inn.char g
  ⟨X, m, ⟨a, ha, c, hc, theta_fraction_restrict_block_locus r inn line m h⟩, z⟩

end LevelAlphabet
end ArtinAllFields.EF.RankInduction₂.Purity₃
