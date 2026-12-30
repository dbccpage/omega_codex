import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.GaloisGlobalCharacters
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneNumber
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.Rat.CompressionRigidity.ScalarExistence
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing StageRingProduct)
variable {p : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W A B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing A] [CommRing B]

theorem vec_back {Y Z : ArtinAllFields.OperatorCalculus.Cx A} {c : Y ⟶ Z} (h : Sh.Isog 1 c) {j} (v : Vec Z j) : ∃ w : Vec Y j, ∀ T U, T ≫ c = c ≫ U → w.val T = v.val U := by
  obtain ⟨g, -, ⟨h⟩⟩ := h
  have z (x) : v.ℓ ((Z.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun v.cocyc x
  have cm {Y Z : ArtinAllFields.OperatorCalculus.Cx A} (f : Y ⟶ Z) (i j x) : (Z.d i j).hom ((f.f i).hom x) = (f.f j).hom ((Y.d i j).hom x) := congr($(f.comm i j).hom x)
  have k (U) : v.val ((g ≫ c) ≫ U) = v.val U := by
    obtain ⟨H⟩ := Nonempty.intro (h.compRight U)
    rw [Vec.val, H.comm, dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl), prevD_eq _ (show (ComplexShape.up ℤ).Rel (j - 1) j by simp)]
    simp [v.cyc, z, Vec.val]
  exact ⟨⟨(g.f j).hom v.v, v.ℓ ∘ₗ (c.f j).hom, by rw [cm, v.cyc, map_zero], LinearMap.ext fun x => (congrArg v.ℓ (cm c _ _ x)).symm.trans (z _), (k (𝟙 _)).trans v.one⟩,
    fun T U e => (show v.val (g ≫ T ≫ c) = _ by rw [e, ← Category.assoc, k])⟩

theorem vec_tens (x : B →+* A) {Y : ArtinAllFields.OperatorCalculus.Cx B} {j} (v : Y.X j) (l : Y.X j →ₗ[B] B) (a : (Y.d j (j + 1)).hom v = 0) (b : ∀ y, l ((Y.d (j - 1) j).hom y) = 0) (one : x (l v) = 1) :
    ∃ c : Vec ((ArtinAllFields.OperatorCalculus.tens x).cx.obj Y) j, ∀ T, c.val ((ArtinAllFields.OperatorCalculus.tens x).cx.map T) = x (l ((T.f j).hom v)) := by
  let _ := x.toAlgebra
  obtain ⟨L, e⟩ : ∃ L : TensorProduct B A (Y.X j) →ₗ[A] A, ∀ y, L (1 ⊗ₜ y) = x (l y) := ⟨(Algebra.linearMap B A ∘ₗ l).liftBaseChange A, fun y => one_smul A (x (l y))⟩
  have d : L ∘ₗ (Y.d (j - 1) j).hom.baseChange A = 0 := by ext; simp [e, b]
  have c : (Y.d j (j + 1)).hom.baseChange A (1 ⊗ₜ v) = 0 := by simp [a]
  exact ⟨⟨(1 : A) ⊗ₜ[B] v, L, c, d, (e v).trans one⟩, fun T => e ((T.f j).hom v)⟩

theorem vec_patch {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} (ae : Sh.FactorsThroughGerm x) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {j} {ι : StageIndex₂ → Type 1} {op : ∀ i, ι i → (Y i ⟶ Y i)}
    {m : ∀ i, ι i → R i.1} (h : ∀ᶠ i in StageUltrafilter₃, ∃ c : Vec (Y i) j, ∀ T, c.val (op i T) = m i T) :
    ∃ c : Vec ((Sh.patchingFunctor x).obj Y) j, ∀ T : ∀ i, ι i, c.val ((Sh.patchingFunctor x).map fun i => op i (T i)) = x fun i => m i (T i) := by
  have ex (i) : ∃ (v : (Y i).X j) (l : (Y i).X j →ₗ[R i.1] R i.1), ((Y i).d j (j + 1)).hom v = 0 ∧ (∀ y, l (((Y i).d (j - 1) j).hom y) = 0) ∧
      ((∃ c : Vec (Y i) j, ∀ T, c.val (op i T) = m i T) → l v = 1 ∧ ∀ T, l (((op i T).f j).hom v) = m i T) := by
    by_cases k : ∃ c : Vec (Y i) j, ∀ T, c.val (op i T) = m i T
    exacts [let ⟨c, e⟩ := k; ⟨c.v, c.ℓ, c.cyc, LinearMap.congr_fun c.cocyc, fun _ => ⟨c.one, e⟩⟩, ⟨0, 0, map_zero _, fun _ => rfl, (absurd · k)⟩]
  choose v l a b e using ex
  have cg {a b : StageRingProduct R} (h : ∀ᶠ i in StageUltrafilter₃, a i = b i) : x a = x b := (RingHom.sub_mem_ker_iff x).1 (ae _ (h.mono fun _ => sub_eq_zero.2))
  obtain ⟨c, k⟩ := vec_tens x (Y := ArtinAllFields.OperatorCalculus.pi Y) (j := j) v ⟨⟨fun y i => l i (y i), fun _ _ => funext fun i => (l i).map_add _ _⟩, fun _ _ => funext fun i => (l i).map_smul _ _⟩ (funext a)
    (fun y => funext fun i => b i (y i)) ((cg (b := 1) (h.mono fun i h => (e i h).1)).trans x.map_one)
  exact ⟨c, fun T => (k (ArtinAllFields.OperatorCalculus.piMap fun i => op i (T i))).trans (cg (h.mono fun i h => (e i h).2 _))⟩

theorem exists_isLocalHom_limit [IsCNL A] [IsCNL B] (f : A →+* B) [IsLocalHom f] : ∃ G : OO A →+* OO B, IsLocalHom G ∧ ∀ a, G (ultraLimitHom A a) = ultraLimitHom B fun i => f (a i) := by
  have l : IsLocalHom (ArtinSoluble.UltraRing.map (ArtinSoluble.UltraRing.map f)) := inferInstance
  exact ⟨_, l, fun _ => rfl⟩

theorem chr_dvd (χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ) (c) : (p : ℤ_[p]) ∣ (χ c).1 - 1 := by
  have e (u : ℤ_[p]) : PadicInt.toZMod u = 1 ↔ (p : ℤ_[p]) ∣ u - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, map_one]
  have o : IsOpen {c | PadicInt.toZMod (χ c).1 = 1} := by
    simp only [e, ← PadicInt.norm_lt_one_iff_dvd]; exact isOpen_lt ((Units.continuous_val.comp χ.continuous).sub continuous_const).norm continuous_const
  obtain ⟨n, h⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem (⟨(PadicInt.toZMod.toMonoidHom.comp ((Units.coeHom _).comp χ.toMonoidHom)).ker, o⟩ : OpenSubgroup S.LevelClassGroup)
  have : PadicInt.toZMod (χ (c ^ p ^ n)).1 = 1 := h c
  rwa [map_pow, Units.val_pow_eq_pow_val, map_pow, ZMod.pow_card_pow, e] at this

theorem one_of_pow (odd : Odd p) {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) {n : ℕ} (n0 : n ≠ 0) (e : u ^ n = 1) : u = 1 := by
  have pr := PadicInt.prime_p (p := p)
  have nd {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) : ¬ (p : ℤ_[p]) ∣ u := fun k => pr.not_dvd_one ((dvd_sub_right k).1 h)
  obtain ⟨k, m, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.1.ne_one
  have h' := h.trans (sub_one_dvd_pow_sub_one u m)
  have a := emultiplicity_pow_prime_pow_sub_pow_prime_pow pr odd h' (nd h') k
  have b := emultiplicity_pow_sub_pow_of_prime pr h (nd h) (n := m) fun k => d (by simpa [ZMod.natCast_eq_zero_iff] using map_dvd PadicInt.toZMod k)
  rw [one_pow] at a b
  rw [← pow_mul', e, sub_self, emultiplicity_zero, b] at a
  by_contra ne
  exact emultiplicity_eq_top.1 (by simpa using a.symm) (.of_prime_left pr (sub_ne_zero.2 ne))

theorem chr_tors (odd : Odd p) (χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ) {v g} (h : g ∈ Tors v) : (χ (S.toCl g)).1 = 1 := by
  obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
  replace e := congrArg (ArtinSoluble.Cl.map (show v.D ≤ F.G from inf_le_right) (Set.subset_univ S.set)) e
  rw [map_pow, ArtinSoluble.Cl.map_cl _ _ (show g.1 ∈ v.D from ⟨h.1, g.2⟩), ArtinSoluble.cl_coe, map_one] at e
  exact one_of_pow odd (chr_dvd χ _) m0.ne' (by rw [← Units.val_pow_eq_pow_val, ← map_pow, show S.toCl g ^ m = 1 from e, map_one]; rfl)

def characterCoordinates (χ : F.G → A) : TCo F 0 → A | .par .w => 0 | .par (.δ _ g _) => χ g.1 - 1 | .η v _ => χ (tau v.1) - 1 | .a v _ => -(χ (frob v.1) - 1)

theorem coordinate_mem_maximalIdeal [IsLocalRing A] (pm : (p : A) ∈ maximalIdeal A) (z : ℤ_[p] →+* A) (χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ) (i) : z (characterCoordinates (fun g => (χ (S.toCl g)).1) i) ∈ maximalIdeal A := by
  refine Ideal.mem_of_dvd _ (map_natCast z p ▸ map_dvd z ?_) pm
  obtain (_ | _) | _ | _ := i
  exacts [dvd_zero _, chr_dvd χ _, chr_dvd χ _, (chr_dvd χ _).neg_right]

theorem exists_of [IsScal p A] (odd : Odd p) (pm : (p : A) ∈ maximalIdeal A) (z : ℤ_[p] →+* A) (χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ) : ∃ (g : 𝕋 A F 0 →ₐ[A] A) (ψ : S.LevelClassGroup →* Aˣ), IsLocalHom g.toRingHom ∧
    (∀ i, g (Ser.X A i) = z (characterCoordinates (fun g => (χ (S.toCl g)).1) i)) ∧ (∀ c, z (χ c) = ψ c) ∧ rel₀ A 0 S ≤ RingHom.ker g ∧ hecke (Cond.all A 0 {} S) ≤ RingHom.ker g ∧ RankOneLetters.GlobalCharacters.IsHeckeDataOf ψ ((uT A F 0).map g) := by
  have : IsLocalHom (algebraMap A A) := ⟨fun _ => id⟩
  obtain ⟨g, e⟩ : ∃ g : 𝕋 A F 0 →ₐ[A] A, ∀ i, g (Ser.X A i) = z (characterCoordinates (fun g => (χ (S.toCl g)).1) i) := ⟨_, Ser.ev_X (coordinate_mem_maximalIdeal pm z χ)⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S.LevelClassGroup →* Aˣ, ∀ c, z (χ c) = ψ c := ⟨(Units.map z.toMonoidHom).comp χ.toMonoidHom, fun _ => rfl⟩
  have loc := (Ser.isLocalHom_iff g).2 fun i => e i ▸ coordinate_mem_maximalIdeal pm z χ i
  have h : RankOneLetters.GlobalCharacters.IsHeckeDataOf ψ ((uT A F 0).map g) := ⟨fun c => Ideal.mem_of_dvd _ (by simpa [hψ] using map_dvd z (chr_dvd χ c)) pm, (e _).trans z.map_zero,
    fun v a => show g (1 + Ser.X _ _) = _ by simp [e, characterCoordinates, hψ], fun v => show 1 + g (Ser.X _ _) = _ by simp [e, characterCoordinates, hψ], fun v => show 1 - g (Ser.X _ _) = _ by simp [e, characterCoordinates, hψ]⟩
  have c : ArtinSoluble.IsCont A fun g => (ψ (S.toCl g)).1 := by
    refine ((ArtinSoluble.isCont_char_iff (χ := ψ)).2 fun r => ?_).comp (map_continuous S.toCl)
    obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (χ := ψ) pm h.small r
    exact Filter.mem_of_superset U.mem_nhds_one hU
  have rel : rel₀ A 0 S ≤ RingHom.ker g := (rel₀_le_ker g).2 ⟨fun v => Fin.forall_fin_one.2 <| by
    rw [show (fun a => g ((uT A F 0).δ v a 0)) = _ from funext (h.δ v)]
    exact ⟨by simp, c.comp continuous_subtype_val, fun a m => by rw [← hψ, chr_tors odd χ m, map_one]⟩, fun v m i => (e _).trans <| by
    have : S.toCl (tau v.1) = 1 := (ArtinSoluble.cl_coe _).symm.trans (ArtinSoluble.cl_eq_one_of_mem_ramKer (ArtinSoluble.I_le_ramKer F.G (S := S.set) (mt S.mem_primes.2 m) (Sh.FixedFieldPlaces.isTau_tau v.2).1))
    simp only [characterCoordinates, this, map_one, Units.val_one, sub_self, map_zero]⟩
  exact ⟨g, ψ, ⟨loc.1⟩, e, hψ, rel, RankOneLetters.GlobalCharacters.hecke_le pm g rel h, h⟩

variable {𝔣 : Frame W 0 S}

theorem exists_eval {g : 𝕋 (OO W) F 0 →ₐ[OO W] OO W} {c : TCo F 0 → W} (m : ∀ i, c i ∈ maximalIdeal W) (h : ∀ i, g (Ser.X _ i) = Fr.const W (c i)) :
    ∃ f : 𝔣.Λ →ₐ[W] W, IsLocalHom f.toRingHom ∧ ∀ a, g (𝔣.ι (ultraLimitHom _ a)) = ultraLimitHom W fun i => f (a i) := by
  have : IsLocalHom (algebraMap W W) := ⟨fun _ => id⟩
  have : IsLocalHom (algebraMap (OO W) (OO W)) := ⟨fun _ => id⟩
  obtain ⟨f, x⟩ : ∃ f : 𝔣.Λ →ₐ[W] W, ∀ k, f (.X k) = c (𝔣.var k) := by
    obtain ⟨e, x⟩ := Ser.exists_equiv (O := W) (σ := Fin 𝔣.r)
    exact ⟨(Ser.ev W fun k => c (𝔣.var k)).comp e.symm.toAlgHom, fun k => by simp [← x, Ser.ev_X fun k => m (𝔣.var k)]⟩
  have fc (a) : f (.C a) = a := by rw [MvPowerSeries.c_eq_algebraMap]; exact f.commutes a
  have l := IsLocalHom.of_surjective f.toRingHom fun a => ⟨_, fc a⟩
  obtain ⟨G, _, hG⟩ := exists_isLocalHom_limit f.toRingHom
  obtain ⟨e, sc, X⟩ := Fr.exists_ser W (Fin 𝔣.r)
  have ext (a b : Ser (OO W) (Fin 𝔣.r) →ₐ[OO W] OO W) := have := Ser.isLocalHom_of_res a fun b => ⟨b, by simp⟩; Ser.hom_ext a b
  have := ext ⟨(g.toRingHom.comp 𝔣.ι).comp e.symm.toRingHom, Sh.Tot.ultralimit_surjective.forall.2 fun c => by
      change g (𝔣.ι (e.symm _)) = _; rw [← sc, e.symm_apply_apply, 𝔣.scalar, g.commutes]⟩
    ⟨G.comp e.symm.toRingHom, Sh.Tot.ultralimit_surjective.forall.2 fun c => by
      change G (e.symm _) = _; rw [← sc, e.symm_apply_apply, hG]; exact congrArg (ultraLimitHom W) (funext fun _ => fc _)⟩ fun k => by
      change g (𝔣.ι (e.symm _)) = G (e.symm _)
      rw [← X, e.symm_apply_apply, show Fr.const 𝔣.Λ (.X k) = ultraLimitHom _ fun _ => .X k from rfl, hG, 𝔣.ι_X, h, ← x]; rfl
  refine ⟨f, l, fun a => .trans ?_ (hG a)⟩
  rw [← e.symm_apply_apply (ultraLimitHom _ a)]
  exact AlgHom.congr_fun this _

attribute [local irreducible] Sh.patchingFunctor Sh.tot in
theorem vec_frame (𝔫 : Sh.Num F) (dp : S.IsDeep) (ρ : RankOneLetters.Root 𝔣) {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Sh.IsSt p (R j)] (φ : ∀ i : StageIndex₂, TruncatedStageRing 𝔣.Λ i.1 →+* R i.1)
    {x : StageRingProduct R →+* A} (ae : Sh.FactorsThroughGerm x) {g : 𝕋 (OO W) F 0 →+* A} (e : g.comp 𝔣.x = x.comp (Sh.sqMap φ)) {m : ∀ i : StageIndex₂, Sh.Oper 1 (R i.1) 𝔫.X (𝔫.lev S i.2) → R i.1}
    (h : ∀ y : Sh.Datum 1 (StageRingProduct R) S, y.Ok → (∀ i a, ((y.at_ i).δ 0 a).1 = φ i (algebraMap 𝔣.Λ _ (ρ.δ a))) →
      ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ c : Vec (Sh.functionChainComplex 𝔫.X (𝔫.lev S i.2) (𝔫.X.principalSeriesAt (R i.1) (𝔫.lev S i.2) (𝔫.stageCharacter₂ y i)) ∅) 0, ∀ T, c.val (Sh.Oper.on T _ _) = m i T) :
    ∃ c : Vec (𝔣.cx (𝔣.ord 𝔫) g) 0, ∀ T, c.val (𝔣.op _ g T) = x fun i => m i (𝔫.push S φ T i) := by
  have ok : ρ.y.st.Ok := Sh.Datum.Small.ok ⟨fun _ => ρ.small, 𝔣.small.η⟩ dp (MC.LValueAlgebra.p_Λ 𝔣)
  have nb {C : Type} [CommRing C] (f : 𝔣.Λ →+* C) : (ρ.y.map f).Numbered :=
    ⟨fun v => funext (Fin.forall_fin_one.2 (by simp [Sh.esym, Sh.Datum.map, RankOneLetters.Root.y, ρ.φ, Finset.powersetCard_one])), fun v _ => by simp [Sh.Datum.poly, Sh.Datum.map, RankOneLetters.Root.y, ρ.τ]⟩
  have w := Sh.HomotopyMultiplicities.ordWild_congr 𝔫 ok (𝔣.small.ok dp (MC.LValueAlgebra.p_Λ 𝔣)) <| Fin.forall_fin_one.2 fun a => by
    rw [show 𝔫.toH S a = _ from 𝔫.lim_part S (fun _ => ArtinAllFields.Cx.wild p 𝔫.K) fun _ => a]
    simp only [(𝔫.stagePlace_wild _ _).1, eventually_const]
    exact congrArg (Units.map _) (ρ.wild _)
  have s := MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta.sharp_congr 𝔫 (z := ρ.y.st) (y := 𝔣.y.st) rfl rfl
  replace h := h _ (ok.change φ) fun _ _ => rfl
  replace nb : ρ.y.st.Numbered := nb _
  generalize ρ.y.st = y at ok nb w s h
  have one : y.disc = 1 := by simp [Sh.Datum.disc, Sh.disc]
  obtain ⟨c, hc⟩ : ∃ c : Vec (𝔫.patchedFlagComplex x ⊥ (y.map (Sh.sqMap φ))) 0, ∀ T : 𝔫.Ops 1 S R, c.val (𝔫.patchedOperatorEnd x ⊥ T _) = x fun i => m i (T i) := by
    unfold Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex; exact (vec_patch ae h :)
  have ch := 𝔫.exists_carries_oop_isog φ ok ae (.inl rfl) nb (by rw [one, map_one, map_one]; exact isUnit_one)
  have cmp := 𝔫.compare_ord ok (MC.LValueAlgebra.ae' 𝔣 g) (.inl rfl) nb
  rw [← e] at ch
  rw [w, s] at cmp
  obtain ⟨a, _, ca, ia⟩ := ch
  obtain ⟨b, _, cb, ib⟩ := cmp
  rw [one, RingHom.map_one, RingHom.map_one, one_pow] at ia
  rw [one, RingHom.map_one, one_pow] at ib
  obtain ⟨c₁, h₁⟩ := vec_back ia c
  obtain ⟨c₂, h₂⟩ := vec_back ib c₁
  exact ⟨c₂, fun T => (h₂ _ _ (cb T)).trans ((h₁ _ _ (ca T)).trans (hc _))⟩

end ArtinAllFields.EF.Rat.CompressionRigidity.ScalarExistence
