import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.ZetaExpansion
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Basic
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.IwasawaProductBasic
set_option linter.unusedSectionVars false
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃ ArtinAllFields.EisensteinLadder ArtinAllFields.EisensteinLadder.LinkLocus

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}
variable {𝔭 : Ideal (Iwasawa O S.LevelClassGroup)}

theorem raise_raise' (h : S ≤ T) (h' : T ≤ U) : raise (raise 𝔭 h) h' = raise 𝔭 (h.trans h') := by
  have e : (Lev.lower h).comp (Lev.lower h') = Lev.lower (h.trans h') := ContinuousMonoidHom.ext fun c => by
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
    simp [lower_toCl]
  ext μ
  simp [raise, Ideal.mem_comap, push_push, e]

theorem zp_raise_eq_comap_down (h : S ≤ T) : zp (raise 𝔭 h) = (zp 𝔭).comap (down h) := by
  ext μ
  simp [zp, raise, down, Ideal.mem_comap, push_mapCoeff]

theorem q_mem {I : Ideal S.Λ} (hp : (p : S.Λ) ∈ I) : (F.q : S.Λ) ∈ I := by
  obtain ⟨m, h, e⟩ := F.q_spec
  rw [e, Nat.cast_pow]
  exact Ideal.pow_mem_of_mem I hp m h

theorem euler' (h : S ≤ T) : ∃ e, down h T.zeta = e * S.zeta ∧
    down h T.zeta' = dash S e * S.zeta + (e + F.q * dash S e) * S.zeta' ∧
    ∀ 𝔮 : Ideal S.Λ, 𝔮.IsPrime → (e ∉ 𝔮 ↔ Spares S T 𝔮) := by
  obtain ⟨e, he, k⟩ := exists_euler h
  refine ⟨e, he, ?_, k⟩
  change down h (dash T T.zeta) = _ + _ * dash S S.zeta
  rw [down_derivative₂, he, derivative_mul₂]

theorem on_raise (h𝔭 : IsLinkLocusPrime 𝔭) (h : S ≤ T) : IsLinkLocusPrime (raise 𝔭 h) := by
  obtain ⟨hp, hX⟩ := h𝔭
  have := hX.prime
  obtain ⟨e, he, he', -⟩ := euler' h
  refine ⟨hp.comap _, ?_⟩
  rw [zp_raise_eq_comap_down]
  refine ⟨Ideal.comap_isPrime _ _, ?_, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_natCast]; exact hX.p_mem
  · rw [Ideal.mem_comap, he]; exact Ideal.mul_mem_left _ _ hX.zeta_mem
  · rw [Ideal.mem_comap, he']; exact add_mem (Ideal.mul_mem_left _ _ hX.zeta_mem) (Ideal.mul_mem_left _ _ hX.zeta'_mem)

theorem on_of_raise [𝔭.IsPrime] {h : S ≤ T} (h𝔭 : IsLinkLocusPrime (raise 𝔭 h)) (s : Spares S T (zp 𝔭)) : IsLinkLocusPrime 𝔭 := by
  have hX := h𝔭.2
  rw [zp_raise_eq_comap_down] at hX
  have hz : (zp 𝔭).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨e, he, he', k⟩ := euler' h
  have ne : e ∉ zp 𝔭 := (k _ hz).2 s
  have hp : (p : S.Λ) ∈ zp 𝔭 := by simpa [Ideal.mem_comap] using hX.p_mem
  have z1 : S.zeta ∈ zp 𝔭 := (hz.mem_or_mem (he ▸ Ideal.mem_comap.1 hX.zeta_mem)).resolve_left ne
  have nu : e + F.q * dash S e ∉ zp 𝔭 := fun m => ne ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (q_mem hp))).1 m)
  refine ⟨inferInstance, hz, hp, z1, (hz.mem_or_mem ?_).resolve_left nu⟩
  exact (Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ z1)).1 (he' ▸ Ideal.mem_comap.1 hX.zeta'_mem)

variable {z z' : Sd F O n}

theorem small_of {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] (η : Γ →* z.Bˣ)
    (h1 : ∀ g, (η g : z.B) - 1 ∈ maximalIdeal z.B) : Pt.Small p η :=
  ⟨maximalIdeal z.B, inferInstance, by rw [CharP.cast_eq_zero]; exact zero_mem _, h1⟩

theorem desc_one_mem {χ : F.G →* z.Bˣ} (h : S.Has χ) (h1 : ∀ g, (χ g : z.B) - 1 ∈ maximalIdeal z.B) (c : S.LevelClassGroup) :
    (S.desc χ c : z.B) - 1 ∈ maximalIdeal z.B := by
  rw [← S.toCl_out c, S.desc_toCl h]; exact h1 _

theorem ι_p_mem {a : O} (h : a ∈ maximalIdeal O) : z.ι a = 0 := by
  rw [IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton'] at h
  obtain ⟨b, rfl⟩ := h
  rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]

theorem local_ofChr {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (η : Γ →* z.Bˣ)
    (h1 : ∀ g, (η g : z.B) - 1 ∈ maximalIdeal z.B) : IsLocalHom (Pt.ofChr z.ι η) := by
  have s := small_of η h1
  refine ⟨fun μ hu => (Iwasawa.isUnit_iff μ).2 ?_⟩
  by_contra no
  have k : μ - algebraMap O _ (aug O Γ μ) ∈ (maximalIdeal z.B).comap (Pt.ofChr z.ι η) := by
    refine (augIdeal_le.2 fun g _ => ?_) (ker_aug.le ?_)
    · simpa [Ideal.mem_comap, Pt.ofChr_of _ s] using h1 g
    · simp [RingHom.mem_ker]
  rw [Ideal.mem_comap, map_sub, Pt.ofChr_algebraMap, ι_p_mem ((mem_maximalIdeal _).2 no), sub_zero] at k
  exact (mem_maximalIdeal _).1 k hu

theorem link_facts (h : z.IsAt S) (j : Fin n) :
    IsLocalHom (Pt.ofChr z.ι (S.desc (z.χ j.castSucc / z.χ j.succ))) ∧
      S.IsLink (zp (RingHom.ker (Pt.ofChr z.ι (S.desc (z.χ j.castSucc / z.χ j.succ))))) ∧
      ∀ g, (Pt.ofChr z.ι (S.desc (z.χ j.castSucc / z.χ j.succ))).chr (S.toCl g) = (z.χ j.castSucc / z.χ j.succ) g := by
  refine ⟨local_ofChr _ (desc_one_mem (Sds.has_div h.has _ _) (Sds.div_one_mem z _ _)), ?_, fun g => ?_⟩
  · have e : zp (RingHom.ker (Pt.ofChr z.ι (S.desc (z.χ j.castSucc / z.χ j.succ)))) = Sds.sp z S j.castSucc j.succ := by
      rw [zp, RingHom.comap_ker]
      exact congrArg RingHom.ker (Pt.ofCharacter_padicIntPoint (p := p) z.ι)
    obtain ⟨i, -, l, u⟩ := Sds.seed h j.succ (Fin.succ_pos j)
    rw [e, show j.castSucc = i from u j.castSucc Fin.castSucc_lt_succ (Sds.chain h j.castSucc j.succ (by simp))]
    exact l
  · rw [Pt.chr_ofChr _ (Sds.small h.has _ _), S.desc_toCl (Sds.has_div h.has _ _)]

theorem raise_ker (h : ∀ i, S.Has (z.χ i)) (l : S ≤ T) (i j : Fin (n + 1)) :
    raise (RingHom.ker (Pt.ofChr z.ι (S.desc (z.χ i / z.χ j)))) l = RingHom.ker (Pt.ofChr z.ι (T.desc (z.χ i / z.χ j))) := by
  refine (RingHom.comap_ker (Pt.ofChr z.ι (S.desc (z.χ i / z.χ j))) (push O (Lev.lower l)).toRingHom).trans
    (congrArg RingHom.ker ((Pt.ofChr_pull z.ι (φ := Lev.lower l) (Sds.small h i j)).trans (congrArg _ (MonoidHom.ext fun c => ?_))))
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
  exact (congrArg (S.desc _) (lower_toCl l g)).trans ((S.desc_toCl (Sds.has_div h i j) g).trans
    (T.desc_toCl (Lev.Has.mono (Sds.has_div h i j) l) g).symm)

theorem exists_last (n : ℕ) (F : Fld E) (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] :
    ∃ P : Ideal (Iwasawa O Γ), P.IsPrime ∧ (p : Iwasawa O Γ) ∈ P ∧
      ∀ (z : Sd F O n) (η : Γ →* z.Bˣ), (∀ g, (η g : z.B) - 1 ∈ maximalIdeal z.B) → P ≤ RingHom.ker (Pt.ofChr z.ι η) := by
  have : IsClosed (CommGroup.torsion Γ : Set Γ) := inferInstance
  let q : Γ →ₜ* Γ ⧸ CommGroup.torsion Γ := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
    rw [← map_natCast (residue O), residue_eq_zero_iff]; exact PComplete.mem_maximalIdeal p O
  refine ⟨RingHom.ker ((mapCoeff (Γ ⧸ CommGroup.torsion Γ) (residue O)).comp (push O q).toRingHom), RingHom.ker_isPrime _, ?_, fun z η h1 μ hμ => ?_⟩
  · rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  · have t : CommGroup.torsion Γ ≤ η.ker := fun g hg => by
      obtain ⟨m, hm, e⟩ := IsOfFinOrder.exists_pow_eq_one (show IsOfFinOrder g from hg)
      refine Units.ext (Sds.eq_one_of_pow (h1 g) hm.ne' ?_)
      rw [← Units.val_pow_eq_pow_val, ← map_pow, e, map_one, Units.val_one]
    let η₀ := QuotientGroup.lift _ η t
    have s₀ : Pt.Small p η₀ := small_of η₀ fun c => QuotientGroup.induction_on c h1
    have e : (Pt.ofChr z.ι η₀).pull q = Pt.ofChr z.ι η :=
      (Pt.ofChr_pull z.ι (φ := q) s₀).trans (congrArg _ (MonoidHom.ext fun g => rfl))
    rw [← e]
    change Pt.ofChr z.ι η₀ (push O q μ) = 0
    have := (ker_mapCoeff (residue O) (IsNoetherian.noetherian _)).le
      (show push O q μ ∈ RingHom.ker (mapCoeff (Γ ⧸ CommGroup.torsion Γ) (residue O)) from hμ)
    refine RingHom.mem_ker.1 ((Ideal.map_le_iff_le_comap.2 fun a ha => ?_) this)
    rw [Ideal.mem_comap, RingHom.mem_ker, Pt.ofChr_algebraMap]
    exact ι_p_mem (by simpa [residue_eq_zero_iff] using ha)

variable (S) in
def coord (N : ℕ) : S.Tor N →ₜ* (Fin N → S.LevelClassGroup) where
  toFun t k := ∏ i ∈ Finset.Iic k, S.art (t i)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [Finset.prod_mul_distrib]
  continuous_toFun := continuous_pi fun k => continuous_finsetProd _ fun i _ => S.art.continuous.comp (continuous_apply i)

theorem coord_emb {N : ℕ} (i k : Fin N) (a : S.H) : coord S N (S.emb i a) k = if i ≤ k then S.art a else 1 := by
  change ∏ m ∈ Finset.Iic k, S.art (S.emb i a m) = _
  simp [Lev.Sd.emb_apply, apply_ite S.art, Finset.prod_ite_eq']

theorem coord_glob (hU : S.HasSplitArtinAndInjectiveUnits) (j : Fin n) (c : S.LevelClassGroup) :
    coord S (n + 1) ((S.glob j.castSucc / S.glob j.succ) c) = Pi.mulSingle j.castSucc c := by
  have g (i k : Fin (n + 1)) : coord S _ (S.glob i c) k = if i ≤ k then c else 1 := by
    change coord S _ (S.emb i (S.sec c)) k = _
    rw [coord_emb, hU.artin_section]
  funext k
  rw [show (S.glob j.castSucc / S.glob j.succ) c = S.glob j.castSucc c / S.glob j.succ c from rfl,
    map_div, Pi.div_apply, g, g]
  rcases lt_trichotomy k j.castSucc with l | rfl | l
  · rw [if_neg (not_le.2 l), if_neg (not_le.2 (l.trans Fin.castSucc_lt_succ)), Pi.mulSingle_eq_of_ne l.ne, div_one]
  · simp
  · rw [if_pos l.le, if_pos (Fin.castSucc_lt_iff_succ_le.1 l), div_self', Pi.mulSingle_eq_of_ne l.ne']

variable (S) in
def coordChr (z : Sd F O n) : Fin (n + 1) → (S.LevelClassGroup →* z.Bˣ) :=
  Fin.snoc (α := fun _ => S.LevelClassGroup →* z.Bˣ) (fun j : Fin n => S.desc (z.χ j.castSucc / z.χ j.succ)) (S.desc (z.χ (Fin.last n)))

theorem prod_coordChr (h : ∀ i, S.Has (z.χ i)) (i : Fin (n + 1)) (g : F.G) :
    ∏ k ∈ Finset.Ici i, coordChr S z k (S.toCl g) = z.χ i g := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [show Finset.Ici (Fin.last n) = {Fin.last n} from Finset.ext fun k => by simp [Fin.last_le_iff], Finset.prod_singleton,
      coordChr, Fin.snoc_last, S.desc_toCl (h _)]
  | cast j ih =>
    rw [show Finset.Ici j.castSucc = insert j.castSucc (Finset.Ici j.succ) from Finset.ext fun k => by
        simp only [Finset.mem_insert, Finset.mem_Ici, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega,
      Finset.prod_insert (by simp), ih, coordChr, Fin.snoc_castSucc, S.desc_toCl (Sds.has_div h _ _), MonoidHom.div_apply, div_mul_cancel]

theorem coordChr_one_mem (h : ∀ i, S.Has (z.χ i)) (k : Fin (n + 1)) (c : S.LevelClassGroup) :
    (coordChr S z k c : z.B) - 1 ∈ maximalIdeal z.B := by
  induction k using Fin.lastCases with
  | last => rw [coordChr, Fin.snoc_last]; exact desc_one_mem (h _) (z.one _) c
  | cast j => rw [coordChr, Fin.snoc_castSucc]; exact desc_one_mem (Sds.has_div h _ _) (Sds.div_one_mem z _ _) c

theorem comap_coord_le (h : ∀ i, S.Has (z.χ i)) (P : Fin (n + 1) → Ideal (Iwasawa O S.LevelClassGroup))
    (le : ∀ k, P k ≤ RingHom.ker (Pt.ofChr z.ι (coordChr S z k))) :
    (Ideal.span {(p : Iwasawa O (Fin (n + 1) → S.LevelClassGroup))} ⊔ ⨆ i, (P i).map (push O ⟨MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.LevelClassGroup) i,
      continuous_mulSingle (A := fun _ : Fin (n + 1) => S.LevelClassGroup) i⟩)).comap (push O (coord S (n + 1))) ≤ z.pt S := by
  let η : (Fin (n + 1) → S.LevelClassGroup) →* z.Bˣ := ∏ k, (coordChr S z k).comp (Pi.evalMonoidHom (fun _ : Fin (n + 1) => S.LevelClassGroup) k)
  have η_apply (c) : η c = ∏ k, coordChr S z k (c k) := MonoidHom.finsetProd_apply ..
  have h1 (c) : (η c : z.B) - 1 ∈ maximalIdeal z.B := by
    rw [← Ideal.Quotient.eq, η_apply, Units.coe_prod, map_prod, map_one]
    exact Finset.prod_eq_one fun k _ => Ideal.Quotient.eq.2 (coordChr_one_mem h k _)
  have s := small_of η h1
  have e : η.comp (coord S (n + 1)).toMonoidHom = S.sum z.χ := by
    refine MonoidHom.pi_ext fun i a => ?_
    change η (coord S (n + 1) (S.emb i a)) = S.sum z.χ (S.emb i a)
    rw [Lev.sum_emb, η_apply, ← S.toCl_out (S.art a), S.desc_toCl (h i), ← prod_coordChr h i]
    simp only [coord_emb, S.toCl_out, apply_ite (coordChr S z _), map_one]
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  have k : Ideal.span {(p : Iwasawa O (Fin (n + 1) → S.LevelClassGroup))} ⊔ ⨆ i, (P i).map (push O ⟨MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.LevelClassGroup) i,
      continuous_mulSingle (A := fun _ : Fin (n + 1) => S.LevelClassGroup) i⟩) ≤ RingHom.ker (Pt.ofChr z.ι η) := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]))
      (iSup_le fun i => Ideal.map_le_iff_le_comap.2 ((le i).trans_eq ?_))
    have ei : η.comp (MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.LevelClassGroup) i) = coordChr S z i := MonoidHom.ext fun c => by
      rw [MonoidHom.comp_apply, η_apply, Fintype.prod_eq_single i fun k hk => by simp [Pi.mulSingle_eq_of_ne hk]]
      simp
    rw [← ei]
    exact congrArg RingHom.ker (Pt.ofChr_pull z.ι s
      (φ := ⟨MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.LevelClassGroup) i, continuous_mulSingle (A := fun _ : Fin (n + 1) => S.LevelClassGroup) i⟩)).symm
  intro μ hμ
  have := k hμ
  rw [EisensteinLadder.Sd.pt, ← e, ← Pt.ofChr_pull z.ι (φ := coord S (n + 1)) s]
  exact this

theorem exists_seed (hP : ∀ P : Fin (n + 1) → Ideal (Iwasawa O S.LevelClassGroup), (∀ i, (P i).IsPrime) → (∀ i, (p : Iwasawa O S.LevelClassGroup) ∈ P i) →
      (Ideal.span {(p : Iwasawa O (Fin (n + 1) → S.LevelClassGroup))} ⊔ ⨆ i, (P i).map (push O ⟨MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.LevelClassGroup) i,
        continuous_mulSingle (A := fun _ : Fin (n + 1) => S.LevelClassGroup) i⟩)).IsPrime)
    (h : z.IsAt S) (h' : z'.IsAt S)
    (H : ∀ j : Fin n, Joined (RingHom.ker (Pt.ofChr z.ι (S.desc (z.χ j.castSucc / z.χ j.succ))))
      (RingHom.ker (Pt.ofChr z'.ι (S.desc (z'.χ j.castSucc / z'.χ j.succ))))) :
    ∃ 𝔤, S.IsSeedPt 𝔤 ∧ 𝔤 ≤ z.pt S ∧ 𝔤 ≤ z'.pt S := by
  choose g og gl gl' using H
  obtain ⟨L, Lp, Lm, Ll⟩ := exists_last (O := O) n F S.LevelClassGroup
  let P : Fin (n + 1) → Ideal (Iwasawa O S.LevelClassGroup) := Fin.snoc (α := fun _ => Ideal (Iwasawa O S.LevelClassGroup)) g L
  have Pc (j : Fin n) : P j.castSucc = g j := Fin.snoc_castSucc ..
  have Pl : P (Fin.last n) = L := Fin.snoc_last ..
  have hp : ∀ i, (P i).IsPrime := Fin.lastCases (Pl ▸ Lp) fun j => (Pc j).symm ▸ (og j).1
  have hm : ∀ i, (p : Iwasawa O S.LevelClassGroup) ∈ P i := Fin.lastCases (Pl ▸ Lm) fun j => (Pc j).symm ▸ (by
    simpa [zp, Ideal.mem_comap] using (og j).2.p_mem)
  have := hP P hp hm
  have le : ∀ (w : Sd F O n), (∀ i, S.Has (w.χ i)) → (∀ j : Fin n, g j ≤ RingHom.ker (Pt.ofChr w.ι (S.desc (w.χ j.castSucc / w.χ j.succ)))) →
      ∀ k, P k ≤ RingHom.ker (Pt.ofChr w.ι (coordChr S w k)) := fun w hw hg k => by
    induction k using Fin.lastCases with
    | last => rw [Pl, coordChr, Fin.snoc_last]; exact Ll w _ (desc_one_mem (hw _) (w.one _))
    | cast j => rw [Pc, coordChr, Fin.snoc_castSucc]; exact hg j
  set 𝔓 := Ideal.span {(p : Iwasawa O (Fin (n + 1) → S.LevelClassGroup))} ⊔ ⨆ i, (P i).map (push O ⟨MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.LevelClassGroup) i,
        continuous_mulSingle (A := fun _ : Fin (n + 1) => S.LevelClassGroup) i⟩) with h𝔓
  have : (𝔓.comap (push O (coord S (n + 1)))).IsPrime := Ideal.comap_isPrime _ _
  have below : 𝔓.comap (push O (coord S (n + 1))) ≤ z.pt S := comap_coord_le h.has P (le z h.has gl)
  refine ⟨_, (h.seed.iff_of_le below).2 (sup_le ?_ ?_), below, comap_coord_le h'.has P (le z' h'.has gl')⟩
  · refine Lev.eis_le_iff.2 ⟨?_, fun i a ha => ?_⟩
    · rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · have z1 : coord S (n + 1) (S.emb i a) = 1 := funext fun k => by rw [coord_emb, S.mem_U.1 ha]; simp
      rw [Ideal.mem_comap, map_sub, map_one, push_of, z1, map_one, sub_self]; exact zero_mem _
  · simp only [Lev.linkIdeal, iSup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.pair_subset_iff, SetLike.mem_coe]
    intro i j lt hz
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt lt)
    obtain ⟨_, -, -, u⟩ := h.seed.seed k.succ (Fin.succ_pos k)
    obtain rfl : i = k.castSucc := (u i lt hz).trans (u _ Fin.castSucc_lt_succ (h.chain _ _ (by simp))).symm
    have m (μ : S.Λ) (hμ : μ ∈ zp (g k)) :
        μ ∈ (𝔓.comap (push O (coord S (n + 1)))).comap ((Pt.univ O (S.Tor (n + 1))).pull (S.glob k.castSucc / S.glob k.succ)).zp := by
      change push O (coord S (n + 1)) (push O (S.glob k.castSucc / S.glob k.succ) (mapCoeff S.LevelClassGroup (padicIntHom p O) μ)) ∈ 𝔓
      rw [push_push, show (coord S (n + 1)).comp (S.glob k.castSucc / S.glob k.succ) =
        ⟨MonoidHom.mulSingle (fun _ : Fin (n + 1) => S.LevelClassGroup) k.castSucc, continuous_mulSingle (A := fun _ : Fin (n + 1) => S.LevelClassGroup) k.castSucc⟩
        from ContinuousMonoidHom.ext fun c => coord_glob (hypU_of_full h.large.toFull) k c]
      exact Ideal.mem_sup_right (Ideal.mem_iSup_of_mem k.castSucc (Ideal.mem_map_of_mem _ ((Pc k).symm ▸ (show mapCoeff S.LevelClassGroup (padicIntHom p O) μ ∈ g k from hμ))))
    exact ⟨m _ (og k).2.zeta_mem, m _ (og k).2.zeta'_mem⟩

end ArtinAllFieldsProofs.IwasawaProductBasic
