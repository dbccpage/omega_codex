import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleMonotone
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.LevelRaising
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}

theorem induction_full {P : F.Lev → Prop} (hS : S.Ample) (hT : T.Ample) (le : S ≤ T) (h0 : P S)
    (step : ∀ V, V.Ample → S ≤ V → ∀ w ∈ T, w ∉ V → P V → P (V.add w)) : P T := by
  obtain ⟨D, d, DT, all⟩ : ∃ D, S.DeepLE D ∧ D ≤ T ∧ ∀ w ∈ T, w.IsDeep F.G → w ∈ D := by
    refine S.induction_add (P := fun T => ∃ D, S.DeepLE D ∧ D ≤ T ∧ ∀ w ∈ T, w.IsDeep F.G → w ∈ D) le ⟨S, .refl S, le_rfl, fun _ h _ => h⟩ ?_
    rintro V - - w - - ⟨D, d, le, all⟩
    by_cases h : w.IsDeep F.G
    · exact ⟨D.add w, d.trans (D.deepLE_add h), fun _ => Or.imp_left (le ·), fun v m k => Or.imp_left (all v · k) m⟩
    refine ⟨D, d, le.trans (V.le_add w), fun v m k => ?_⟩
    rw [← prime_mem_primes, primes_add, Finset.mem_insert, prime_mem_primes, eq_comm, F.prime_eq_iff] at m
    obtain ⟨g, hg, rfl⟩ | m := m
    exacts [(h (k.smul hg)).elim, all v m k]
  refine D.induction_add DT (S.induction_add d.le h0 fun V a b w m => step V (hS.mono ⟨a, fun v m => d.deep v (b m)⟩) a w (DT m))
    fun V a b => step V (hT.anti b fun w m e => a (all w m e)) (d.le.trans a)

theorem exists_mem (S : F.Lev) : ∃ w, w ∈ S := E.P_nonempty.imp fun _ h => S.isLevel.pPlaces_subset (E.P_subset h)

theorem const_mem_ends (e : ℕ → Bool) (J : Finset (Fin N)) : (fun _ => J) ∈ S.ends e N ↔ (fun _ => J) ∈ T.ends e N := by
  have k {S T : F.Lev} (h : (fun _ => J) ∈ S.ends e N) : (fun _ => J) ∈ T.ends e N :=
    ⟨⟨J, fun _ => by simp⟩, fun K k => h.2 K fun _ => k ⟨_, T.prime_mem_primes.2 (exists_mem T).choose_spec⟩⟩
  exact ⟨k, k⟩

theorem const_mem_raise (le : S ≤ T) (𝒮 : Set (S.Fam N)) (J) : (fun _ => J) ∈ raise T 𝒮 ↔ (fun _ => J) ∈ 𝒮 :=
  ⟨fun ⟨_, m, k⟩ => Set.mem_of_eq_of_mem (funext fun v => k ⟨v, T.mem_primes.2 (le (S.mem_primes.1 v.2))⟩ v rfl) m,
    fun h => ⟨_, h, fun _ _ _ => rfl⟩⟩

variable [IsLocalRing R]

theorem distinct {y : Pt O (T.Tor N) R} (unr : T.Unr S y) (reg : T.IsRegularPt y.centre) (eis : T.eis O N ≤ y.centre)
    {w : Place p} (m : w ∈ T) (hw : w ∉ S) {φ}
    (fr : w.IsFrob F.G φ) (i k : Fin N) (ne : i ≠ k) : of O (T.emb i (T.loc w φ)) - of O (T.emb k (T.loc w φ)) ∉ y.centre := by
  classical
  intro e
  let c := Fld.Lev.Sd.ch y.centre
  have all (g) : c (T.emb i (T.loc w g) / T.emb k (T.loc w g)) = 1 := by
    by_cases hg : g ∈ w.D ⊓ F.G
    swap; · simp [T.loc_of_not_mem_D hg]
    let ψ := (T.emb i / T.emb k).comp (T.locHom w)
    have hψ (g) : ψ g = T.emb i (T.loc w g) / T.emb k (T.loc w g) := rfl
    obtain ⟨g, h, rfl⟩ := fr.D_le (K := F.K) (H := (c.ker.comap ψ.toMonoidHom).map (Subgroup.subtype _))
      ((w.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ ((Fld.Lev.Sd.isClosed_ker _).preimage ψ.continuous))
      (fun g h => ⟨⟨g, w.I_le_D h.1, h.2⟩, show c (ψ _) = 1 by
        have u (i) : c (T.emb i (T.loc w g)) = 1 := Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.2 (by simp [← Pt.coe_chr, unr w hw g h.1])
        rw [hψ, map_div, u, u, div_one], rfl⟩)
      ⟨⟨φ, fr.mem_D, fr.1⟩, show c (ψ _) = 1 by rw [hψ, map_div, div_eq_one]; exact Units.ext (Ideal.Quotient.eq.2 e), rfl⟩ hg
    exact h
  obtain ⟨u, hu⟩ := E.P_nonempty
  have uS (S : F.Lev) : F.prime u ∈ S.primes := S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset hu))
  let v : T.primes := ⟨_, T.prime_mem_primes.2 m⟩
  have uv : (⟨_, uS T⟩ : T.primes) ≠ v := fun e => hw (S.prime_mem_primes.1 (by rw [← show F.prime u = F.prime w from congr(($e).1)]; exact uS S))
  suffices le : T.famIdeal O (fun u => if u = v then {i} else {k}) ≤ y.centre by
    simpa [uv, ne] using reg _ ⟨1, one_pos, by omega, fun u => by split <;> rfl⟩ le v ⟨_, uS T⟩
  refine Ideal.span_le.2 ?_
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have : T.torusElementOfFamily (fun u => if u = v then {i} else {k}) a = T.emb k a * (T.emb i (T.incl v (T.proj v a)) / T.emb k (T.incl v (T.proj v a))) := by
    clear_value v
    refine funext fun l => T.ext_proj fun u => (T.proj_part _ u a).trans ?_
    have : T.proj u (T.incl v (T.proj v a)) = if u = v then T.proj u a else 1 := by
      split_ifs with h
      · subst h; simp
      · exact T.proj_incl_of_ne (fun e => h (Subtype.ext e)) _
    by_cases h : u = v <;> by_cases h1 : l = i <;> by_cases h2 : l = k <;>
      first | omega | simp [Fld.Lev.Sd.emb_apply, this, h, h1, h2, ne, ne.symm]
  obtain ⟨g, hg⟩ := toCl_surjective _ _ (T.proj v a)
  have lo : T.incl v (T.proj v a) = T.loc w ((F.mover w)⁻¹ * g * F.mover w) := by
    rw [← hg, T.loc_eq_incl v.1 (F.mover_mem w) (F.mover_smul w)]
    simp [mul_assoc]
  refine Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.1 (show c _ = 1 from ?_)
  rw [this, lo, map_mul, all, mul_one]
  exact Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.2 ((eis_le_iff.1 eis).2 k a ha)

theorem infinite_order {y : Pt O (T.Tor (n + 2)) R} (unr : T.Unr S y) (reg : T.IsRegularPt y.centre) (eis : T.eis O _ ≤ y.centre) (le : S ≤ T)
    {w : Place p} (m : w ∈ T) (hw : w ∉ S) {φ : F.G} (fr : w.IsFrob F.G φ) : ¬ IsOfFinOrder (S.toCl φ) := fun h => by
  obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one h
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    simpa only [map_natCast] using (residue_eq_zero_iff (y p)).2 (eis p_mem_eis))
  have one (i) : of O (T.emb i (T.loc w φ)) - 1 ∈ y.centre := by
    have := unr.sub_one_mem le eis i (a := T.loc w φ ^ p ^ k) (by rwa [map_pow, map_pow, T.artin_loc m φ fr.mem_D, Fld.Lev.Sd.lower_toCl])
    simp only [Ideal.mem_comap, ← residue_eq_zero_iff, map_sub, map_pow, map_one] at this ⊢
    exact eq_zero_of_pow_eq_zero (n := p ^ k) (by rwa [sub_pow_char_pow, one_pow])
  exact distinct unr reg eis m hw fr 0 1 (by simp) (by simpa only [sub_sub_sub_cancel_right] using sub_mem (one 0) (one 1))

theorem tail_congr {δ : T.Tor N →ₜ* Γ} {x : Pt O Γ R} (hS : S.Ample) (hT : T.Ample) (le : S ≤ T) (unr : T.Unr S (x.pull δ))
    (eis : T.eis O _ ≤ (x.pull δ).centre) {l : T.LevelClassGroup → Iwasawa O Γ} (hl : IsLetter l) :
    integ (Pa.tail δ le_rfl 0) l - integ (Pa.tail (δ.comp (S.toTor T N le_rfl)) le 0) l ∈ x.centre := by
  let q : Pt O Γ _ := Ideal.Quotient.mk x.centre
  have sh (χ : T.LevelClassGroup →ₜ* Γ) (μ) : mapCoeff _ q (shift χ μ) = (q.pull χ).taylor μ :=
    (RingHom.congr_fun (Pt.taylor_map ((Pt.univ O Γ).pull χ) q) μ).symm
  have : Pa.tail δ le_rfl 0 - Pa.tail (δ.comp (S.toTor T N le_rfl)) le 0 ∈ RingHom.ker (mapCoeff T.LevelClassGroup q) := by
    rw [RingHom.sub_mem_ker_iff, Patched.tail, Patched.tail, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sh, sh]; congr 2
    refine q.pull_congr fun a => div_eq_one.1 ?_
    have := unr.sub_one_mem le eis i (a := T.sec (lower le_rfl a) / S.mapH T le_rfl (S.sec (lower le a))) (by
      rw [map_div, map_div, S.map_art_mapH_eq_art le, (Fld.Lev.Ample.hypU hS).artin_section, (Fld.Lev.Ample.hypU hT).artin_section, ← T.toCl_out a, Fld.Lev.Sd.lower_toCl, div_self'])
    rw [← map_div]
    refine Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.2 ?_
    simpa [Pt.pull_apply, glob] using this
  have _ : CA.IsCNL (Iwasawa O Γ) := {}
  rw [ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker] at this
  rw [← hl.integ_linear.map_sub]
  exact OperatorCalculus.CoefficientChange.map_mem (hl.integ_linear.mk' _) (I := x.centre) (J := x.centre) (fun _ h => h)
    ((Ideal.smul_top_eq_map (S := Iwasawa (Iwasawa O Γ) T.LevelClassGroup) x.centre).ge this) |> (Ideal.mul_top x.centre).le

theorem nil_of_seed [IsArtinianRing R] {y : Pt O (S.Tor N) R} (h : S.IsSeedPt y.centre) : IsNilpotent ((S.eis O N).map y) ∧ S.Nil y := by
  obtain ⟨k, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  have : (S.eis O N).map y ^ k = ⊥ := le_bot_iff.1 ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 h.eis_le) k).trans e.le)
  exact ⟨⟨k, this⟩, h, k, by rwa [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]⟩

theorem exists_cm {A : Type} [CommRing A] [IsNoetherianRing A] [IsCM A] (P : Ideal A) [P.IsPrime] :
    ∃ (B : Type) (_ : CommRing B) (_ : CA.IsCNL B) (_ : IsCM B) (b : A →+* B), b.Flat ∧ (maximalIdeal B).comap b = P := by
  let L := Localization.AtPrime P
  refine ⟨AdicCompletion (maximalIdeal L) L, inferInstance, {}, inferInstance, (algebraMap L _).comp (algebraMap A L),
    .comp (RingHom.flat_algebraMap_iff.2 inferInstance) (RingHom.flat_algebraMap_iff.2 inferInstance), ?_⟩
  rw [← Ideal.comap_comap, maximalIdeal_comap]; exact Localization.AtPrime.comap_maximalIdeal

theorem T_ne_top (H : Pa.Imports) (hS : S.Polar) (e : ℕ → Bool) {y : Pt O (S.Tor (n + 1)) R} (nil : S.Nil y) : Pa.toEnds.T e y ≠ ⊤ := by
  have seed := nil.seed
  generalize hy : y.centre = 𝔰 at seed
  have := seed.prime
  obtain ⟨z, hz⟩ := H.exists_seedWord hS.1 (δ := .id _) (𝔰 := 𝔰) hS.hypP ⟨.id _, fun _ => rfl⟩ (by rwa [← hy, ← Pt.centre_pull, Pt.pull_id, hy])
  let u : Pt O (S.Tor (n + 1)) 𝔰.ResidueField := algebraMap _ _
  have cu := H.cuts hS e (x := u) hz ⟨1, by
    rw [pow_one, Pt.pull_id]; exact (Ideal.map_eq_bot_iff_le_ker _).2 (seed.eis_le.trans 𝔰.ker_algebraMap_residueField.ge)⟩
    fun a ha => Ne.isUnit (mt Ideal.algebraMap_residueField_eq_zero.1 ha)
  have key {R : Type} [CommRing R] [IsLocalRing R] {y : Pt O (S.Tor (n + 1)) R} (nil : S.Nil y) (hy : y.centre = 𝔰) :
      Pa.toEnds.T e y = ⊤ ↔ OperatorCalculus.ideal u (Pa.on (.id _) e z) (topDeg F (n + 1)) = ⊤ := by
    have un (a) (ha : a ∉ 𝔰) : IsUnit (y a) := not_not.1 fun h => ha (hy.le h)
    have cy := H.cuts hS e (x := y) hz (nil.nil.imp fun k h => by rw [Pt.pull_id, ← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 h) un
    obtain ⟨g, hg⟩ : ∃ g : 𝔰.ResidueField →+* ResidueField R, g.comp u = (residue R).comp y :=
      ⟨Ideal.ResidueField.lift 𝔰 ((residue R).comp y) (fun a ha => (residue_eq_zero_iff _).2 (hy.ge ha)) fun a ha => (un a ha).map (residue R),
        RingHom.ext fun a => Ideal.ResidueField.lift_algebraMap (I := 𝔰) (f := (residue R).comp y) (hf₂ := fun a ha => (un a ha).map (residue R)) ..⟩
    have top {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] (I : Ideal A) :
        I = ⊤ ↔ I.map f = ⊤ := ⟨fun h => by rw [h, Ideal.map_top], not_imp_not.1 fun h =>
      ((Ideal.map_mono (le_maximalIdeal h)).trans_lt (map_maximalIdeal_lt_top f)).ne⟩
    rw [top g, ← cu.ideal_map, hg, cy.ideal_map, ← top, H.ideal_eq hS e (hy ▸ hz) (by rwa [Pt.pull_id]), Pt.pull_id]
  have : (maximalIdeal O).IsPrincipal := ⟨_, IsCoef.maximalIdeal_eq⟩
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O).out 5 1).1 this
  have := ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ O
  obtain ⟨B, _, _, _, b, fl, hb⟩ : ∃ (B : Type) (_ : CommRing B) (_ : CA.IsCNL B) (_ : IsCM B) (b : Pt O (S.Tor (n + 1)) B),
      b.Flat ∧ b.centre = 𝔰 := exists_cm 𝔰
  obtain ⟨J, ⟨-, _, on⟩, -⟩ := not_forall₂.1 (mt sInf_eq_top.2 (H.isCyc hS e (x := b) (hb ▸ seed) fl).ne)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  rw [Ne, key nil hy, ← key on.nil ((b.centre_map _).trans hb), on.eq_bot]
  exact bot_ne_top

theorem isUnit_val (H : Pa.Imports) (hS : S.Polar) (le : S ≤ T) {e : ℕ → Bool} {δ : S.Tor (n + 1) →ₜ* Γ} {x : Pt O Γ R} {z}
    (hz : Pa.IsSeedWord δ x.centre z) (cu : OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1))) (bot : OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) = ⊥)
    {l : T.LevelClassGroup → Iwasawa O Γ} (hl : IsLetter l) {r : R} (v : OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) ((Pa.ch δ).Z _ T l) r) :
    IsUnit r ↔ integ (Pa.tail δ le 0) l ∉ x.centre := by
  obtain ⟨c, k⟩ := H.val_eis hS e hz.par le
  have ce : Pt.centre ((residue R).comp x) = x.centre := x.centre_map (residue R)
  have := k ((residue R).comp x) z (by rw [Pt.centre_pull, ce]; exact hz.seed) (by
    rw [ce]
    exact ⟨hz.letter, hz.unit, fun i => (hz.polar i).imp fun _ h =>
      ⟨h.1, h.2.1, fun j m => Ideal.map_le_iff_le_comap.2 hz.seed.eis_le (h.2.2 j m)⟩⟩)
    (fun i a ha => (residue_eq_zero_iff _).2 (hz.seed.eis_le (IU_le_eis_ideal i ha))) [l] (by simpa using hl)
  rw [show Pa.on δ e [l] = (Pa.ch δ).Z _ T l from List.prod_singleton] at this
  replace this := (cu.val_map (residue R) v).iff.1 this
  rw [cu.ideal_map, bot, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at this
  rw [← isUnit_map_iff (residue R), this, List.map_singleton, List.prod_singleton, RingHom.comp_apply, isUnit_map_iff (residue R),
    Algebra.smul_def, map_mul, IsUnit.mul_iff, and_iff_right ((c.isUnit.map _).map x)]
  exact not_not.symm

end ArtinAllFields.CyclicPatchedModules.LevelRaising
