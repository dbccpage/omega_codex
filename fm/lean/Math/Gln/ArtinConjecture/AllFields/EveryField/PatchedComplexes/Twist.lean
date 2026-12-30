import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartTwist
open CategoryTheory Filter _root_.ArtinAllFields.Cx
open ArtinSoluble (NatHyperfilter)
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {Λ A : Type} [CommRing Λ] [CommRing A]

structure IsTwist (f : S.LevelClassGroup →* Λˣ) (y y' : Datum N Λ S) : Prop where
  δ : ∀ k v, Gal.Wild v → ∀ g ∈ Gal.Dec v, y.δ k (S.loc v.place g.1) = f (S.toCl g) * y'.δ k (S.loc v.place g.1)
  η : ∀ v : Tame S, (1 + y.poly v).comp (.C (f (S.toCl (Gal.frob v.1.1))).1 * (.X + 1) - 1) = .C (f (S.toCl (Gal.tau v.1.1))).1 * (1 + y'.poly v)
  s : ∀ (v : Tame S) i, y.s v i = (f (S.toCl (Gal.frob v.1.1))).1 ^ (i.1 + 1) * y'.s v i

theorem IsTwist.map {f : S.LevelClassGroup →* Λˣ} {y y' : Datum N Λ S} (h : IsTwist f y y') (φ : Λ →+* A) : IsTwist ((Units.map φ.toMonoidHom).comp f) (y.map φ) (y'.map φ) := by
  have e (y : Datum N Λ S) (v) : (y.map φ).poly v = (y.poly v).map φ := by simp [Datum.poly, Datum.map, Polynomial.map_sum]
  exact ⟨fun k v w g m => by simp [Datum.map, h.δ k v w g m], fun v => by simpa [e, Polynomial.map_comp] using congrArg (Polynomial.map φ) (h.η v), by simp [Datum.map, h.s]⟩

theorem wildPartLimit_ext {G : Type} [CommGroup G] (f f' : S.H →* G) (V : Set (Pl D.K))
    (h : ∀ v : F.Prime, v.place ∈ S → Gal.Wild v → D.pl v 0 ∈ V → ∀ g ∈ Gal.Dec v, f (S.loc v.place g.1) = f' (S.loc v.place g.1)) (a) :
    f (D.toH S (part V a)) = f' (D.toH S (part V a)) := by
  rw [← S.prod_incl_proj (D.toH S _), map_prod, map_prod, FixedFieldPlaces.wildPartLimit_apply, part_part, FixedFieldPlaces.lim_part]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [S.proj_part]
  split_ifs with k
  swap; simp only [map_one]
  obtain ⟨m, w, k⟩ := Eventually.exists k
  replace w := (D.stagePlace_wild v m).1.1 w
  obtain ⟨g, e⟩ := ArtinSoluble.toCl_surjective _ _ (S.proj v (D.lim S fun _ => a))
  rw [← e, ← ArtinSoluble.cl_coe, ← S.loc_place]
  exact h v (S.mem_primes.1 v.2) w ((D.stagePlace_wild v m).2.2 w ▸ k) ⟨g, g.2.2⟩ g.2.1

structure Good (f : S.LevelClassGroup →* Λˣ) (m : ℕ) (χ : (Af D.K)ˣ →* Λˣ) : Prop where
  cls : IsClassFn (D.lev S m) χ
  wild : ∀ a, χ (part (wild p D.K) a) = f (S.art (D.toH S a))
  ord : ∀ (v : Tame S) a, χ a ^ p ^ depth p (D.pl v m) = 1
  ϖ : ∀ v : Tame S, χ (D.gen v m).ϖ = f (S.toCl (Gal.frob v.1.1))
  τ : ∀ v : Tame S, χ (D.gen v m).τ = f (S.toCl (Gal.tau v.1.1))

theorem near (k : ℕ) (c : S.LevelClassGroup) : ∀ᶠ x in nhds c, ∃ y, y ^ p ^ k * c = x :=
  mem_of_superset (((ArtinSoluble.IsFiniteZpModule.isOpen_range_pow (p := p) (G := S.LevelClassGroup) k).preimage (continuous_div_right' c)).mem_nhds ⟨1, by simp⟩)
    fun _ ⟨y, e⟩ => ⟨y, eq_div_iff_mul_eq'.1 e⟩

theorem exists_good' (st : IsSt p Λ) (dp : S.IsDeep) {f : S.LevelClassGroup →* Λˣ} (sm : ∀ c, IsNilpotent ((f c).1 - 1)) : ∃ χ : ℕ → (Af D.K)ˣ →* Λˣ,
    (∀ a, ∀ᶠ m in NatHyperfilter, χ m (a m) = f (D.limCl S a)) ∧ (∀ᶠ m in NatHyperfilter, Good D f m (χ m)) ∧ ∀ v ∉ S.primes, ∀ᶠ m in NatHyperfilter, χ m (unif (D.pl v m)) = f (S.toCl (Gal.frob v)) := by
  obtain ⟨k, o⟩ := FixedFieldPlaces.exists_exponent st
  replace o (c) : f c ^ p ^ k = 1 := Units.ext (o _ (sm c))
  obtain ⟨χ, c, e⟩ := D.exists_chrCl S (f := f) ((IsLocallyConstant.iff_eventually_eq _).2 fun c => (near k c).mono fun _ ⟨y, q⟩ => by rw [← q, map_mul, map_pow, o, one_mul])
  have L := D.isLimCl S
  refine ⟨χ, e, ?_, fun v n => by rw [← L.frob _ (mt S.mem_primes.2 n) _ (Gal.isFrob_frob v), F.prime_place]; exact e _⟩
  have all {P : ℕ → (Af D.K)ˣ → Prop} (h : ∀ a : ℕ → _, ∀ᶠ m in NatHyperfilter, P m (a m)) : ∀ᶠ m in NatHyperfilter, ∀ a, P m a :=
    (h fun m => Classical.epsilon (¬ P m ·)).mono fun m h a => by_contra fun n => Classical.epsilon_spec (p := (¬ P m ·)) ⟨a, n⟩ h
  have on (V : ℕ → Set (Pl D.K)) (le : ∀ m, V m ⊆ D.lev S m) (a : ℕ → (Af D.K)ˣ) : ∀ᶠ m in NatHyperfilter, χ m (part (V m) (a m)) = f (S.art (D.lim S fun m => part (V m) (a m))) := by
    rw [← L.unram _ (.of_forall fun m v n => by rw [Lc.valuation_part, if_neg (n <| le m ·)])]; exact e _
  have tm (v : Tame S) := on (fun m => {(D.gen v m).w}) fun m => Set.singleton_subset_iff.2 ⟨_, v.1.2, rfl⟩
  have w : ∀ᶠ m in NatHyperfilter, ∀ a, χ m (part (wild p D.K) a) = f (S.art (D.toH S a)) := all fun a => by
    filter_upwards [on _ (fun m => (D.isLev S m).wild) a, FixedFieldPlaces.chr_spec (Λ := Λ) D S k fun m => part (wild p D.K) (a m)] with m h g
    obtain ⟨i, g⟩ := g (f.comp S.art.toMonoidHom) fun _ => o _
    exact h.trans (g.symm.trans (i.wild _))
  have ord : ∀ᶠ m in NatHyperfilter, ∀ a, χ m a ^ p ^ k = 1 := all fun a => (e a).mono fun _ h => h ▸ o _
  have mem (v : Tame S) := S.mem_primes.1 v.1.2
  have deep (v : Tame S) : Gal.Deep v.1.1 := (dp _ (mem v)).resolve_left v.2
  filter_upwards [w, ord, eventually_all.2 fun v => FixedFieldPlaces.le_depth D (deep v) k, eventually_all.2 fun v => tm v fun m => (D.gen v m).ϖ,
    eventually_all.2 fun v => tm v fun m => (D.gen v m).τ] with m w ord le a b
  refine ⟨c m, w, fun v a => by rw [← pow_mul_pow_sub p (le v), pow_mul, ord, one_pow], fun v => ?_, fun v => ?_⟩
  · simpa only [fun m => (D.valid _ v.2 m).ϖ_at, D.lim_ϖ, Tame.φ, S.artin_loc (mem v) _ (Gal.frob_mem _)] using a v
  · simpa only [fun m => (D.valid _ v.2 m).τ_at, D.lim_τ, Tame.τ, S.artin_loc (mem v) _ (Gal.tau_mem v.2)] using b v

theorem exists_good (st : IsSt p Λ) (dp : S.IsDeep) {f : S.LevelClassGroup →* Λˣ} (sm : ∀ c, IsNilpotent ((f c).1 - 1)) : ∃ χ : ℕ → (Af D.K)ˣ →* Λˣ,
    (∀ᶠ m in NatHyperfilter, Good D f m (χ m)) ∧ ∀ v ∉ S.primes, ∀ᶠ m in NatHyperfilter, χ m (unif (D.pl v m)) = f (S.toCl (Gal.frob v)) :=
  (exists_good' D st dp sm).imp fun _ => And.right

theorem TwistedIso.IntertwinesUpToScalar.commOr {G ι : Type} [Group G] {θ : G →* Λˣ} {V V'} {a : TwistedIso θ V V'} {c : ι → Λ} {U : ι → _} {U' : ι → _} (h : ∀ k, a.IntertwinesUpToScalar (c k) (U k) (U' k))
    (e : ∀ k l, U k ≫ U l = U l ≫ U k) (e' : ∀ k l, U' k ≫ U' l = U' l ≫ U' k) : ∀ k, a.IntertwinesUpToScalar (c k) (commOr U k) (commOr U' k) := by
  rwa [Sh.commOr, Sh.commOr, if_pos e, if_pos e']

open MonoidalCategory in
theorem TwistedComplexIso.sharp {G ι : Type} [Group G] [Fintype ι] {θ θ' θ'' : G →* Λˣ} {Y Y' V V'} (a : TwistedComplexIso θ Y Y') {b : TwistedIso θ' V V'} (e : ∀ g, θ g * θ' g = θ'' g) {c : ι → Λˣ}
    {U : ι → _} {U' : ι → _} (h : ∀ k, b.IntertwinesUpToScalar (c k) (U k) (U' k)) (s s' : ι → Λ) (hs : ∀ k, s k = c k * s' k) (u u') :
    Nonempty (TwistedComplexIso θ'' ((Kos.ofNat (fun k => NatTrans.mapHomologicalComplex ((tensoringRight _).map (U k)) _) u s ⋙ Sh.kos).obj Y)
      ((Kos.ofNat (fun k => NatTrans.mapHomologicalComplex ((tensoringRight _).map (U' k)) _) u' s' ⋙ Sh.kos).obj Y')) :=
  TwistedComplexIso.kos (a.tensor b e) c fun k i => ((h k).tensor (a.t i) e).sub (hs k)

variable {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {f : ∀ j, S.LevelClassGroup →* (R j)ˣ} {y y' : Datum N (StageRingProduct R) S}

variable (f y y') in
inductive Pair : Tower N D.K R → Tower N D.K R → Prop
  | ord : Pair (D.ordWild y) (D.ordWild y')
  | blk {M} (B : Blk N M D.K) (π) : B.V ⊆ wild p _ → (∀ j v, Gal.Wild v → D.pl v 0 ∈ B.V → ∀ g ∈ Gal.Dec v, f j (S.toCl g) = 1) → Pair ((D.blkWild y B).obj π) ((D.blkWild y' B).obj π)

variable {D} (ok : y.Ok) (ok' : y'.Ok) (tw : ∀ i : StageIndex₂, IsTwist (f i.1) (y.at_ i) (y'.at_ i))
include ok ok' tw

theorem Pair.wild {V V'} (h : Pair D f y y' V V') {i : StageIndex₂} {χ} (g : Good D (f i.1) i.2 χ) : Nonempty (TwistedComplexIso (th N D.X (wild p D.K) χ) (V i) (V' i)) := by
  have e (k a) : D.stageCharacter₂ y i k (part (Cx.wild p D.K) a) = χ (part (Cx.wild p D.K) a) * D.stageCharacter₂ y' i k (part (Cx.wild p D.K) a) := by
    rw [D.stageCharacter_part_wild ok, D.stageCharacter_part_wild ok', g.wild, ← FixedFieldPlaces.wildPartLimit_part]
    exact wildPartLimit_ext D _ ((f i.1).comp S.art.toMonoidHom * (y'.at_ i).δ k) _ (fun v s w _ x m => by rw [(tw i).δ k v w x m, ← S.artin_loc s x m]; rfl) a
  cases h with
  | ord => exact ⟨(principalSeriesTwistIso D.X g.cls.smooth e).single⟩
  | blk B π le z =>
    refine ⟨parabolicComplexTwist D.X g.cls.smooth e (fun a => ?_) (π i)⟩
    rw [← Set.inter_eq_right.2 le, ← part_part, g.wild]
    exact wildPartLimit_ext D ((f i.1).comp S.art.toMonoidHom) 1 _ (fun v s w b x m => (congrArg (f i.1) (S.artin_loc s x m)).trans (z _ v w b x m)) a

theorem Pair.sharp {V V'} (h : Pair D f y y' V V') : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ χ, Good D (f i.1) i.2 χ →
    Nonempty (TwistedComplexIso (th N D.X (D.lev S i.2) χ) ((D.sharp y).obj V i) ((D.sharp y').obj V' i)) := by
  filter_upwards [D.isChart ok, D.isChart ok'] with i c c' χ g
  have := ok.ring i.1
  obtain ⟨a⟩ := h.wild ok ok' tw g
  obtain ⟨b, hb⟩ := exists_chart (N := N) (χ := χ) D.X c c' g.ord fun v => by rw [g.ϖ, g.τ]; exact (tw i).η v
  have m := th_mul (N := N) (χ := χ) D.X (D.isLev S i.2).wild
  rw [D.lev_diff] at m
  have s := TwistedIso.IntertwinesUpToScalar.commOr (fun k : Tame S × Fin N => hb k.1 k.2) (fun _ _ => c.comm D.X.odd ..) fun _ _ => c'.comm D.X.odd ..
  exact (a.sharp m s (fun k => y.s k.1 k.2 i) (fun k => y'.s k.1 k.2 i) (fun k => by rw [g.ϖ]; exact (tw i).s k.1 k.2) (D.symAt_comm y i) (D.symAt_comm y' i) :)

theorem Pair.exists_iso {V V'} (h : Pair D f y y' V V') {χ : ∀ j, ℕ → (Af D.K)ˣ →* (R j)ˣ} (g : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Good D (f i.1) i.2 (χ i.1 i.2))
    {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (𝒜 : ℕ → _) (sp : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) :
    ∃ e : (D.cx S x 𝒜).obj ((D.sharp y).obj V) ⟶ (D.cx S x 𝒜).obj ((D.sharp y').obj V'), IsIso e ∧
      ∀ T T' : D.Ops N S R, (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Conj (χ i.1 i.2) (T i) (T' i)) → (D.op x 𝒜 T).app _ ≫ e = e ≫ (D.op x 𝒜 T').app _ := by
  have := h.sharp ok ok' tw
  generalize (D.sharp y).obj V = Y, (D.sharp y').obj V' = Y' at this ⊢
  obtain ⟨e, he⟩ := skolem.1 ((g.and this).mono fun i g => (g.2 _ g.1).some.chains (sp i.2) g.1.cls)
  have sq {Z Z' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {e : ∀ i, Z i ⟶ Z' i} {a : ∀ i, Z i ⟶ Z i} {b : ∀ i, Z' i ⟶ Z' i} (h : ∀ᶠ i in StageUltrafilter₃, a i ≫ e i = e i ≫ b i) :
      (patchingFunctor x).map a ≫ (patchingFunctor x).map e = (patchingFunctor x).map e ≫ (patchingFunctor x).map b :=
    ((patchingFunctor x).map_comp a e).symm.trans (.trans (ae.map_congr h) ((patchingFunctor x).map_comp e b))
  exact ⟨(patchingFunctor x).map e, ae.map_isIso (he.mono fun _ h => h.1), fun T T' c => (sq ((he.and c).mono fun i h => h.1.2 (T i) (T' i) h.2) :)⟩

variable (D) in
theorem exists_twist (sm : ∀ j c, IsNilpotent ((f j c).1 - 1)) : ∃ t : D.Ops N S R → D.Ops N S R, ∀ {V V'}, Pair D f y y' V V' →
    ∀ {A : Type} [CommRing A] {x : StageRingProduct R →+* A}, FactorsThroughGerm x → ∀ 𝒜 : ℕ → _, (∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) →
    ∃ e : (D.cx S x 𝒜).obj ((D.sharp y).obj V) ⟶ (D.cx S x 𝒜).obj ((D.sharp y').obj V'), IsIso e ∧
      (∀ T, (D.op x 𝒜 T).app _ ≫ e = e ≫ (D.op x 𝒜 (t T)).app _) ∧ ∀ v ∉ S.primes, ∀ k, (D.op x 𝒜 (D.hecke N S R v k)).app _ ≫ e =
        e ≫ (x (fun i => f i.1 (S.toCl (Gal.frob v))) ^ k • (D.op x 𝒜 (D.hecke N S R v k)).app _) := by
  choose χ g fr using fun j => exists_good D (ok.ring j) ok.deep (sm j)
  replace g : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Good D (f i.1) i.2 (χ i.1 i.2) := Pat.eventually_stageUltrafilter_iff.2 (.of_forall g)
  choose t ht using fun T : D.Ops N S R => skolem.1 (g.mono fun i g => exists_conj g.cls (T i))
  refine ⟨t, fun {V V'} h A _ x ae 𝒜 sp => ?_⟩
  obtain ⟨e, iso, k⟩ := h.exists_iso ok ok' tw g ae 𝒜 sp
  refine ⟨e, iso, fun T => k _ _ (ht T), fun v n j => (k _ (fun i => (f i.1 (S.toCl (Gal.frob v))).1 ^ j • D.hecke N S R v j i) ?_).trans (congrArg _ ?_)⟩
  · refine Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun l => ?_)
    filter_upwards [fr l v n, D.mem_lev S v] with m a b
    rw [← a]
    exact conj_hecke (D.isLev S m) (mt b.1 n) j
  · rw [← map_pow]
    exact NatTrans.congr_app (patchOp_smul D.X (D.lev S) x _ 𝒜 (D.hecke N S R v j) _) ((D.sharp y').obj V')

end ArtinAllFields.EF.Sh.ChartTwist
