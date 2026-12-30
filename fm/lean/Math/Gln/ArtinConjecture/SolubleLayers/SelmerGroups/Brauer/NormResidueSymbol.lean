import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.CyclicClasses
noncomputable section
namespace ArtinSoluble.Brauer.Artin
open Filter NumberField ClassFieldsTheory.K
open CharactersWithLocalConditions (Fld Gal placeUnderMaximalIdeal₃)
open WeilDeligneTheory (Pt IdeleGroup₄ principalIdele₄ AbG)
open WeilDeligneTheory.F (atI)

theorem hy : ClassFieldsTheory.S.Hy := ClassFieldsTheory.S.hy ClassFieldsTheory.firstInequality_holds ClassFieldsTheory.heckeFunctionalEquation_holds₃

theorem field {U : Subgroup GQ} (hU : IsOpen (U : Set GQ)) : ∃ (k : Fld) (_ : NumberField k), Gal k = U :=
  let ⟨k, h, e⟩ := GQ.exists_field hU; ⟨k, { to_finiteDimensional := h }, e⟩

variable {k L : Fld} [NumberField k] [NumberField L] {χ : GQ → T} {a : Gm} {U : Subgroup GQ} {n : ℕ} {σ : GQ} {v : QPlace}

theorem le_of_gal {k L : Fld} (h : Gal L ≤ Gal k) : k ≤ L := fun _ hx => CharactersWithLocalConditions.mem_of_fixed fun _ hg => CharactersWithLocalConditions.mem_Gal.1 (h hg) _ hx

theorem D_eq (v : QPlace) : v.D = CharactersWithLocalConditions.Dec v.ideal := v.D_eq

def gm (u : kˣ) : Gm := .mk (u : k) (by simp)
@[simp] theorem val_gm (u : kˣ) : (gm u).val = (u : k) := rfl
theorem fix_gm (u : kˣ) : Fix (Gal k) (gm u) := fun _ hg => Gm.ext (CharactersWithLocalConditions.mem_Gal.1 hg _ u.1.2)
theorem exists_gm (f : Fix (Gal k) a) : ∃ u : kˣ, gm u = a :=
  ⟨.mk0 ⟨a.val, CharactersWithLocalConditions.mem_of_fixed fun g hg => congrArg Gm.val (f g hg)⟩ fun h => a.val_ne (congrArg Subtype.val h), Gm.ext rfl⟩

variable (k) in
abbrev pt (v : QPlace) : Pt := ⟨k, inferInstance, @placeUnderMaximalIdeal₃ k _ v.ideal v.isMaximal, v.ideal, v.isMaximal, rfl⟩

theorem pt_surj (w : ClassFieldsTheory.Pl k) : ∃ v, (pt k v).v = w := ⟨⟨_, (WeilDeligneTheory.ptV k w).max⟩, IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV k w).ov⟩

theorem pt_smul {g : GQ} (hg : g ∈ Gal k) (v : QPlace) : (pt k (g • v)).v = (pt k v).v := by
  ext x
  change algebraMap (𝓞 k) (𝓞 Qb) x ∈ (g • v).ideal ↔ algebraMap (𝓞 k) (𝓞 Qb) x ∈ v.ideal
  refine Ideal.mem_pointwise_smul_iff_inv_smul_mem.trans (iff_of_eq (congrArg _ ?_))
  exact RingOfIntegers.ext (CharactersWithLocalConditions.mem_Gal.1 (inv_mem hg) _ (x : k).2)

theorem pt_inj (v w : QPlace) (e : (pt k v).v = (pt k w).v) : ∃ g : GQ, g ∈ Gal k ∧ g • v = w := by
  obtain ⟨g, hg, h⟩ := CharactersWithLocalConditions.trans_primes k v.ideal w.ideal (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e :)
  exact ⟨g, hg, QPlace.ext h.symm⟩

theorem nat_mem {m : ℕ} : (m : 𝓞 k) ∈ (pt k v).v.asIdeal ↔ v.char ∣ m := by
  change algebraMap (𝓞 k) (𝓞 Qb) m ∈ v.ideal ↔ _
  rw [map_natCast, v.natCast_mem_iff]

def comp (ω : IdeleGroup₄ k →* Multiplicative T) (w : ClassFieldsTheory.Pl k) : kˣ →* Multiplicative T := ω.comp ((atI w).comp (CharactersWithLocalConditions.loc w))

def s (U : Subgroup GQ) (v : QPlace) (χ : GQ → T) (a : Gm) : T := Classical.epsilon fun t =>
  ∃ (k : Fld) (_ : NumberField k) (x : IsChar (Gal k) χ) (ω : _) (u : kˣ), Gal k = U ∧ IsArtinMapAlmostEverywhere k x.hom ω ∧ gm u = a ∧
    t = (comp ω (pt k v).v u).toAdd

theorem s_eq (x : IsChar (Gal k) χ) {ω} (h : IsArtinMapAlmostEverywhere k x.hom ω) (v : QPlace) (u : kˣ) :
    s (Gal k) v χ (gm u) = (comp ω (pt k v).v u).toAdd := by
  have : ∀ (P : T → Prop) t, P t → (∀ t', P t' → t' = t) → Classical.epsilon P = t :=
    fun P t a b => b _ (Classical.epsilon_spec ⟨t, a⟩)
  refine this _ _ ⟨k, ‹_›, x, ω, u, rfl, h, rfl, rfl⟩ ?_
  rintro _ ⟨k', _, x', ω', u', e, h', eu, rfl⟩
  obtain rfl : k' = k := le_antisymm (le_of_gal e.ge) (le_of_gal e.le)
  rw [h.uniq hy.1 h', show u' = u from Units.ext (Subtype.ext (congrArg Gm.val eu))]

theorem op (x : IsChar (Gal k) χ) : Op (k := k) x.hom := by
  obtain ⟨W, hW⟩ := x.le_ker
  obtain ⟨N, _, e⟩ := field (U := W.toSubgroup) W.isOpen
  exact ⟨N, inferInstance, fun g hg => (hW ⟨g.2, e.le hg⟩).2⟩

theorem setup (o : Ok U χ a) : ∃ (k : Fld) (_ : NumberField k) (x : IsChar (Gal k) χ) (ω : _) (u : kˣ),
    IsArtinMapAlmostEverywhere k x.hom ω ∧ Gal k = U ∧ gm u = a := by
  obtain ⟨k, _, rfl⟩ := field o.isOpen
  obtain ⟨u, e⟩ := exists_gm o.fix
  obtain ⟨ω, h, -⟩ := (op o.char).art hy.1
  exact ⟨k, ‹_›, o.char, ω, u, h, rfl, e⟩

theorem cut (x : IsChar (Gal k) χ) : ∃ (L : Fld) (_ : NumberField L), AbG k L ∧ Cut (k := k) x.hom L :=
  let ⟨L, h, c⟩ := (op x).cut; ⟨L, { to_finiteDimensional := h.2.1 }, h, c⟩

theorem approx {w : ClassFieldsTheory.Pl k} (hn : 0 < n) (b : (w.adicCompletion k)ˣ) : ∃ u t, b = t ^ n * CharactersWithLocalConditions.loc w u := by
  obtain ⟨u, hu, -⟩ := ClassFieldsTheory.B.approx (atI w b) {w} _ fun v => WeilDeligneTheory.pow_nhds v hn.ne'
  obtain ⟨t, ht⟩ := hu w (by simp)
  rw [map_mul, map_inv, ClassFieldsTheory.B.finiteComponent_localIdele, WeilDeligneTheory.ideleComponent_principalIdele₂, mul_inv_eq_iff_eq_mul] at ht
  exact ⟨u, t, ht⟩

theorem norm_eq {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (y : Gen U χ n σ) (r : U →* E ≃ₐ[F] E)
    (rs : Function.Surjective r) (rk : ∀ g, r g = 1 ↔ χ g = 0) (b : E) :
    algebraMap F E (Algebra.norm F b) = ∏ j ∈ Finset.range n, r (⟨σ, y.mem⟩ ^ j) b := by
  have key : ∀ (j : ℕ) g, r (⟨σ, y.mem⟩ ^ j) = r g ↔ j • unit n = χ g := fun j g => by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, rk]
    change χ ((σ ^ j)⁻¹ * g) = 0 ↔ _
    rw [y.mul _ (inv_mem (pow_mem y.mem j)) _ g.2, y.inv (pow_mem y.mem j), y.pow y.mem, y.val, neg_add_eq_zero]
  have bij : Function.Bijective fun j : Fin n => r (⟨σ, y.mem⟩ ^ j.1) := by
    refine ⟨fun i j e => Fin.ext ?_, rs.forall.2 fun g => ?_⟩
    · have := ((key _ _).1 e).trans (y.pow y.mem j)
      rwa [y.val, unit_inj y.pos, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
    · obtain ⟨j, hj, e⟩ := exists_unit y.pos (y.kill g g.2)
      exact ⟨⟨j, hj⟩, (key _ _).2 e⟩
  have := Finite.of_surjective _ bij.2
  have := IsGalois.finiteDimensional_of_finite F E
  rw [Algebra.norm_eq_prod_automorphisms, Finset.prod_range]
  exact (bij.prod_comp (· b)).symm

theorem hensel (hn : 0 < n) (l₀ : (pt k v).IsLocalExtension (pt L v)) {f₀} (hf₀ : (pt k v).IsExt (pt L v) f₀) (u : Lˣ) (t : (pt k v).K)
    (e : f₀ t ^ n = algebraMap L _ (u : L)) :
    ∃ b, Fix (CharactersWithLocalConditions.Dec v.ideal ⊓ Gal k) b ∧ n • b = gm u := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b, hb⟩ := (gm u).exists_div hn
  have f0 : ∀ a, Fix ⊥ a := by simp [Fix]
  obtain ⟨W, h1, h2, h3⟩ := ((spread_le (N := Gal L) L.fixingSubgroup_isOpen bot_le).and
    ((f0 b).spread.and (f0 (.mk _ ((Qb.zeta_prim n).ne_zero hn.ne'))).spread)).exists
  obtain ⟨M, _, eM⟩ := field (U := W.toSubgroup) W.isOpen
  rw [bot_sup_eq, ← eM] at h1 h2 h3
  obtain ⟨b, rfl⟩ := exists_gm h2
  obtain ⟨ζ, hζ⟩ := exists_gm h3
  have l₁ : (pt L v).IsLocalExtension (pt M v) := ⟨le_of_gal h1, rfl⟩
  have l : (pt k v).IsLocalExtension (pt M v) := ⟨l₀.1.trans l₁.1, rfl⟩
  have gal : CharactersWithLocalConditions.GalOver k M := ⟨l.1, fun g _ h hh => eM.ge (W.isNormal'.conj_mem h (eM.le hh) g)⟩
  obtain ⟨f, hf, ef⟩ : ∃ f, (pt k v).IsExt (pt M v) f ∧ f t ^ n = algebraMap M _ ((b : M) ^ n) := by
    obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ l₁
    refine ⟨f.comp f₀, ClassFieldsTheory.Loc.ext_comp l₀.1 l₁.1 hf₀ hf, ?_⟩
    rw [RingHom.comp_apply, ← map_pow, e, hf.2 u (b ^ n) (congrArg Gm.val hb.symm)]
  let _ := f.toAlgebra
  obtain ⟨-, r, -, -, -, hr⟩ := ClassFieldsTheory.locGal _ _ l (fun g hg h hh =>
    ⟨(CharactersWithLocalConditions.Dec _).mul_mem ((CharactersWithLocalConditions.Dec _).mul_mem hg.1 hh.1) ((CharactersWithLocalConditions.Dec _).inv_mem hg.1), gal.2 g hg.2 h hh.2⟩) f hf
  let i := algebraMap M (pt M v).K
  have pr : IsPrimitiveRoot (ζ : M) n := .of_map_of_injective (f := M.val)
    (by rw [show M.val ζ = _ from congrArg Gm.val hζ]; exact Qb.zeta_prim n) Subtype.val_injective
  have b0 : i b ≠ 0 := (map_ne_zero i).2 b.ne_zero
  obtain ⟨j, -, hj⟩ := (pr.map_of_injective i.injective).eq_pow_of_pow_eq_one (ξ := f t / i b) (by
    rw [div_pow, ef, map_pow]; exact div_self (pow_ne_zero _ b0))
  have et : i (ζ ^ j * b : Mˣ) = f t := by rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hj, div_mul_cancel₀ _ b0]
  refine ⟨gm (ζ ^ j * b), fun g hg => Gm.ext ?_, hb ▸ Gm.ext ?_⟩
  · refine congrArg Subtype.val (i.injective (a₂ := (ζ ^ j * b : Mˣ)) ((hr ⟨g, hg⟩ (ζ ^ j * b : Mˣ) ⟨_, ClassFieldsTheory.I.map_mem gal ⟨g, hg.2⟩ _⟩ rfl).symm.trans ?_))
    change r _ (i (ζ ^ j * b : Mˣ)) = i (ζ ^ j * b : Mˣ)
    rw [et]; exact (r _).commutes t
  · exact congrArg Subtype.val (show ((ζ : M) ^ j * b) ^ n = b ^ n by rw [mul_pow, pow_right_comm, pr.pow_eq_one]; simp)

theorem norm (o : Ok U χ a) (y : Gen (v.D ⊓ U) χ n σ) :
    (IsNorm U χ n σ a → s U v χ a = 0) ∧ (s U v χ a = 0 → IsNorm (v.D ⊓ U) χ n σ a) := by
  rw [D_eq] at y ⊢
  obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
  obtain ⟨L, _, hL, c⟩ := cut x
  have l : (pt k v).IsLocalExtension (pt L v) := ⟨hL.1, rfl⟩
  have gal := galois_of_abelian hL
  have key : s (Gal k) v χ (gm u) = 0 ↔ ∃ b : (pt L v).Kˣ, algebraMap k _ (u : k) = (pt k v).nm (pt L v) b := by
    rw [s_eq x h]; exact (hy.lg _ _ l hL _ _ ω c (h.spec hy.1 hL c).1).1 (CharactersWithLocalConditions.loc _ u)
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ l
  let _ := f.toAlgebra
  simp only [key, WeilDeligneTheory.F.localNorm_eq₂ l.1 ((WeilDeligneTheory.F.isExt_iff l.1).1 hf)]
  obtain ⟨_, r, rs, rk, -, hr⟩ := ClassFieldsTheory.locGal _ _ l (fun g hg h hh =>
    ⟨(CharactersWithLocalConditions.Dec _).mul_mem ((CharactersWithLocalConditions.Dec _).mul_mem hg.1 hh.1) ((CharactersWithLocalConditions.Dec _).inv_mem hg.1), gal.2 g hg.2 h hh.2⟩) f hf
  let i := algebraMap L (pt L v).K
  have N : ∀ b : Lˣ, ∃ d : Lˣ, ∑ j ∈ Finset.range n, σ ^ j • gm b = gm d ∧ f (Algebra.norm (pt k v).K (i b)) = i d := fun b => by
    have : ∀ j : ℕ, ∃ d : Lˣ, σ ^ j • gm b = gm d := fun j =>
      ⟨.mk0 ⟨_, ClassFieldsTheory.I.map_mem gal ⟨σ ^ j, (pow_mem y.mem j).2⟩ b⟩ fun h => (σ ^ j • gm b).val_ne (congrArg Subtype.val h), rfl⟩
    choose d hd using this
    refine ⟨∏ j ∈ Finset.range n, d j, by ext; simp [hd], (norm_eq y r rs (fun g =>
      (rk g).trans ((and_iff_right g.2.1).trans (c ⟨g, g.2.2⟩).symm)) _).trans ?_⟩
    rw [Units.coe_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ => hr _ _ _ (congrArg Gm.val (hd j).symm)
  constructor
  · rintro ⟨b, hb, e⟩
    obtain ⟨b, rfl⟩ := exists_gm (k := L) fun g hg => hb g (CharactersWithLocalConditions.Gal_anti hL.1 hg) ((c ⟨g, CharactersWithLocalConditions.Gal_anti hL.1 hg⟩).2 hg)
    obtain ⟨d, e1, e2⟩ := N b
    exact ⟨CharactersWithLocalConditions.loc _ b, f.injective ((hf.2 u d (congrArg Gm.val (e.symm.trans e1))).trans e2.symm)⟩
  · rintro ⟨b, e⟩
    obtain ⟨b, t, rfl⟩ := approx y.pos b
    obtain ⟨d, e1, e2⟩ := N b
    obtain ⟨u', eu⟩ := exists_gm (((fix_gm u).mono (CharactersWithLocalConditions.Gal_anti hL.1)).sub (fix_gm d))
    replace eu := add_eq_of_eq_sub eu
    obtain ⟨z, fz, ez⟩ := hensel (v := v) y.pos l hf u' (Algebra.norm (pt k v).K t.1) <|
      mul_right_cancel₀ ((map_ne_zero i).2 d.ne_zero) <| by
        refine .trans ?_ ((hf.2 u (u' * d) (congrArg Gm.val eu.symm)).trans (map_mul i _ _))
        rw [e, ← e2, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_mul, map_pow, map_pow]; rfl
    refine ⟨z + gm b, fun g hg h0 => by rw [smul_add, fz g hg, fix_gm b g ((c ⟨g, hg.2⟩).1 h0)], ?_⟩
    simp [Finset.sum_add_distrib, fz _ (pow_mem y.mem _), e1, ez, eu]

theorem no_real (h : Cx (Gal k)) (w : InfinitePlace k) : ¬ w.IsReal := fun hw => by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := Qb) w
  obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC w.embedding (Subsingleton.elim _ _)
  beta_reduce at hw
  rw [← w.mk_embedding, ← hg, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff] at hw
  exact h g (CharactersWithLocalConditions.mem_Gal.2 fun x hx => g.eq_symm_apply.1
    (Qb.toC.injective ((Qb.toComplex_conj _).trans (RingHom.congr_fun hw ⟨x, hx⟩))))

theorem hasse (o : Ok U χ a) (cx : Cx U) (y : Gen U χ n σ) (h0 : ∀ v, s U v χ a = 0) : IsNorm U χ n σ a := by
  obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
  obtain ⟨L, _, hL, c⟩ := cut x
  let _ := ClassFieldsTheory.I.alg hL.1
  obtain ⟨b, hb⟩ := ClassFieldsTheory.hasseF k L hL.1 hL ⟨σ, y.mem, fun g hg => by
      obtain ⟨j, -, e⟩ := exists_unit y.pos (y.kill g hg)
      exact ⟨j, by simpa using (c ⟨_, (y.shift hg e 0).1⟩).1 (y.shift hg e 0).2⟩⟩
    (ClassFieldsTheory.secondInequality_holds k L hL.2.1 (galois_of_abelian hL)) u ⟨fun w P hP ho z l e => by
      obtain rfl : (pt k ⟨P, hP⟩).v = w := IsDedekindDomain.HeightOneSpectrum.ext ho
      subst e
      exact ((hy.lg (pt k ⟨P, hP⟩) z l hL _ _ ω c (h.spec hy.1 hL c).1).1 (CharactersWithLocalConditions.loc _ u)).1
        ((s_eq x h ⟨P, hP⟩ u).symm.trans (h0 _)), fun w => (no_real cx w w.2).elim⟩
  obtain ⟨_, r, rs, hr, rk⟩ := ClassFieldsTheory.I.gal_res (galois_of_abelian hL)
  have e := norm_eq y r rs (fun g => (rk g).trans (c g).symm) b
  rw [hb] at e
  refine ⟨gm (.mk0 b fun h => by simp [-map_pow, h, y.pos.ne'] at e), fun g hg h => fix_gm _ g ((c ⟨g, hg⟩).1 h),
    Gm.ext (.trans ?_ (congrArg L.val e.symm))⟩
  rw [Gm.val_sum, map_prod]
  exact Finset.prod_congr rfl fun j _ => (hr ((⟨σ, y.mem⟩ : Gal k) ^ j) b).symm

theorem res {U' : Subgroup GQ} (o : Ok U χ a) (hU : IsOpen (U' : Set GQ)) (le : U' ≤ U) (v : QPlace) :
    s U' v χ a = U'.relIndex (v.D ⊓ U) • s U v χ a := by
  rw [D_eq]
  obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
  obtain ⟨L, _, rfl⟩ := field hU
  have l : (pt k v).IsLocalExtension (pt L v) := ⟨le_of_gal le, rfl⟩
  obtain ⟨N, hN⟩ := ClassFieldsTheory.existsIdeleNorm_holds k L l.1
  obtain ⟨u', e⟩ := exists_gm ((fix_gm u).mono le)
  rw [s_eq x h, ← e, s_eq (x.mono le) (h.norm hy.1 hN), ← toAdd_pow, ← map_pow]
  refine congrArg (fun z => (ω z).toAdd) (ideleNorm_localIdele_of_le l hN (b := CharactersWithLocalConditions.loc _ u') ?_)
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ l
  let _ := f.toAlgebra
  have := Algebra.norm_algebraMap (S := (pt L v).K) (algebraMap k (pt k v).K u)
  rw [WeilDeligneTheory.locDeg l hf, WeilDeligneTheory.F.ab_D l, Subgroup.inf_relIndex_left] at this
  rw [WeilDeligneTheory.F.localNorm_eq₂ l.1 ((WeilDeligneTheory.F.isExt_iff l.1).1 hf), map_pow]
  exact this.symm.trans (congrArg _ (hf.2 u u' (congrArg Gm.val e.symm)))

theorem ev_prod {ω : IdeleGroup₄ k →* Multiplicative T} (h : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω) (u : kˣ) :
    ∃ S₀, ∀ S ≥ S₀, ∏ w ∈ S, comp ω w u = ω (1, (principalIdele₄ k u).2) := by
  refine eventually_atTop.1 ((((WeilDeligneTheory.F.tends_prod (principalIdele₄ k u)).div_const' (1, (principalIdele₄ k u).2)).eventually
    (h.1.eventually_mem (by rw [div_self']; exact ω.ker.one_mem))).mono fun S hS => ?_)
  rwa [SetLike.mem_coe, MonoidHom.mem_ker, map_div, div_eq_one, map_prod] at hS

theorem finite (o : Ok U χ a) : ∃ n, ∀ v : QPlace, n < v.char → s U v χ a = 0 := by
  obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
  obtain ⟨S, hS⟩ := ev_prod h.1 u
  choose z hz using pt_surj (k := k)
  refine ⟨S.sup fun w => (z w).char, fun v hv => ?_⟩
  have := hS _ (Finset.subset_cons (a := (pt k v).v) fun hm => hv.not_ge (Finset.le_sup_of_le hm
    (Nat.le_of_dvd (z _).char_prime.pos ((nat_mem (k := k)).1 (by
      have := (nat_mem (k := k) (v := z (pt k v).v)).2 dvd_rfl; rwa [hz] at this)))))
  rw [Finset.prod_cons, hS S le_rfl, mul_eq_right] at this
  rwa [s_eq x h]

theorem sum (o : Ok U χ a) (cx : Cx U) {ι : Type} [Fintype ι] (v : ι → QPlace) (inj : ∀ i j, ∀ g ∈ U, g • v i = v j → i = j)
    (h0 : ∀ w, (∀ i, ∀ g ∈ U, g • v i ≠ w) → s U w χ a = 0) : ∑ i, s U (v i) χ a = 0 := by
  classical
  obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
  obtain ⟨S, hS⟩ := ev_prod h.1 u
  have : ∏ i, comp ω (pt k (v i)).v u = ω (1, (principalIdele₄ k u).2) := by
    rw [← hS (S ∪ Finset.univ.image (β := ClassFieldsTheory.Pl k) fun i => (pt k (v i)).v) Finset.subset_union_left]
    refine Finset.prod_of_injOn (fun i => (pt k (v i)).v) (fun i _ j _ e => ?_)
      (fun i _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (fun w _ hw => ?_) fun _ _ => rfl
    · obtain ⟨g, hg, e⟩ := pt_inj (k := k) (v i) (v j) e
      exact inj i j g hg e
    obtain ⟨w, rfl⟩ := pt_surj w
    rw [← toAdd_eq_zero, ← s_eq x h]
    exact h0 w fun i g hg e => hw ⟨i, by simp, by rw [← e]; exact (pt_smul hg (v i)).symm⟩
  have e : ω ((principalIdele₄ k u).1, 1) = 1 := MonoidHom.mem_ker.1 (C0_le hy.1 h.1 ⟨rfl, fun w => (no_real cx w.1 w.2).elim⟩)
  have e' := h.1.2 u
  rw [← Prod.fst_mul_snd (principalIdele₄ k u), map_mul, e, one_mul, ← this] at e'
  simp only [s_eq x h]
  rw [← toAdd_prod, toAdd_eq_zero]
  exact e'

theorem range (hU : IsOpen (U : Set GQ)) (x : IsChar U χ) (v : QPlace) (t : T) :
    (∃ a, Fix U a ∧ s U v χ a = t) ↔ ∃ g ∈ v.D ⊓ U, χ g = t := by
  rw [D_eq]
  obtain ⟨k, _, x, ω, -, h, rfl, -⟩ := setup (a := 0) ⟨hU, x, fun _ _ => smul_zero _⟩
  obtain ⟨L, _, hL, c⟩ := cut x
  have key := (hy.lg (pt k v) (pt L v) ⟨hL.1, rfl⟩ hL _ _ ω c (h.spec hy.1 hL c).1).2
  constructor
  · rintro ⟨a, f, rfl⟩
    obtain ⟨u, rfl⟩ := exists_gm f
    obtain ⟨g, hg, e⟩ := (key _).1 ⟨CharactersWithLocalConditions.loc _ u, rfl⟩
    exact ⟨g, hg, by rw [s_eq x h]; exact e⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨b, e⟩ := (key _).2 ⟨⟨g, hg.2⟩, hg, rfl⟩
    obtain ⟨n, σ, y⟩ := x.exists_gen
    obtain ⟨u, t, rfl⟩ := approx y.pos b
    obtain ⟨d, -, ed⟩ := (key _).1 ⟨t, rfl⟩
    rw [map_mul, map_mul, map_pow, map_pow, ← ed, show x.hom d ^ n = 1 from y.kill d d.2, one_mul] at e
    exact ⟨_, fix_gm u, (s_eq x h v u).trans e⟩

theorem frob (o : Ok ⊤ χ a) (ha : a.val = v.char) (hI : ∀ g ∈ v.I, χ g = 0) (φ) (hφ : v.IsFrob φ) : s ⊤ v χ a = χ φ⁻¹ := by
  obtain ⟨k, _, x, ω, u, h, e, rfl⟩ := setup o
  obtain ⟨L, _, hL, c⟩ := cut x
  have hk : k = ⊥ := le_bot_iff.1 (le_of_gal (e ▸ le_top))
  have key := (h.spec hy.1 hL c).1.2 (pt k v).v v.ideal v.isMaximal rfl (fun g hg => hI g hg) ⟨φ⁻¹, e ▸ trivial⟩
    (by subst hk; exact QPlace.isFrob_iff_isFrob_ideal_inv.1 hφ) (CharactersWithLocalConditions.loc _ u)
  have h0 : (v.char : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 v.char_prime.ne_zero
  have hp : (Ideal.span {(v.char : 𝓞 k)}).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 k)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      show Module.finrank ℚ k = 1 from IntermediateField.finrank_eq_one_iff.2 hk, pow_one]
    exact v.char_prime)
  have h1 := (pt k v).v.intValuation_singleton h0 ((hp.isMaximal (mt Ideal.span_singleton_eq_bot.1 h0)).eq_of_le
    (pt k v).v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (nat_mem.2 dvd_rfl))).symm
  rw [← (pt k v).v.valuation_of_algebraMap (K := k), Algebra.cast, map_natCast, ← show (u : k) = v.char from Subtype.ext ha] at h1
  rw [WeilDeligneTheory.F.od, show Valued.v (CharactersWithLocalConditions.loc (pt k v).v u).1 = _ from ((pt k v).v.valuedAdicCompletion_eq_valuation' (u : k)).trans h1,
    WithZero.log_exp, neg_neg, zpow_one] at key
  rw [← e, s_eq x h]; exact key

def symbols : Symbols where
  s := s
  sub o f v := by
    obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
    obtain ⟨u', rfl⟩ := exists_gm f
    rw [show gm u - gm u' = gm (u / u') by rw [sub_eq_iff_eq_add]; ext; simp]
    simp only [s_eq x h, map_div, toAdd_div]
  nsmul {_ χ _} o v j := by
    obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
    rw [show j • gm u = gm (u ^ j) from Gm.ext rfl, s_eq x h, map_pow]
    exact s_eq (χ := j • χ) ⟨x.sm.comp (j • ·), fun g hg h hh => by simp [x.mul g hg h hh]⟩ (h.comp (powMonoidHom j)) v u
  res := res
  smul o g hg v := by
    obtain ⟨k, _, x, ω, u, h, rfl, rfl⟩ := setup o
    rw [s_eq x h, s_eq x h, pt_smul hg]
  finite := finite
  sum := sum
  range := range
  hasse := hasse
  norm := norm
  frob := frob

end ArtinSoluble.Brauer.Artin
