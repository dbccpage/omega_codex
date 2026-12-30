import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.InitialPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.WildCharacters
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem std_zero_condition (Z) : (zer D b Z).Std n b := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
theorem std_blk : (blk D b).Std n b := std_zero_condition ∅
theorem std_sheet : ({} : Cond D.K).Std n (n + 1) := ⟨fun _ _ _ => (if_neg fun h => by omega).symm, fun _ h => h.elim⟩
theorem cut_le (C : Cut n) : C.c + C.k ≤ n ∧ C.c' + C.k' ≤ n ∧ C.edge < n := by
  obtain ⟨k, k', _ | _, e⟩ := C <;> simp only [Cut.c, Cut.c', Cut.edge, cond] <;> omega

theorem t_mem_summand (l : c + k ≤ n) (j : Fin k) : (uS O D.K k).t j ∈ summand 𝔭 c k ↔ (uS O D.K n).t ⟨c + j, by omega⟩ ∈ 𝔭 := by
  have : subMap O D.K n c k ((uS O D.K k).t j) = blockParameter₂ c k (uS O D.K n).t j := congrArg (·.t j) (map_subMap (O := O) (D := D) l)
  rw [Ideal.mem_comap, this, blockParameter₂, dif_pos]

theorem summand_summand {c' k'} (l : c + k ≤ n) (l' : c' + k' ≤ k) (t : ∀ j : Fin n, j < c + c' ∨ c + c' + k' ≤ j → (uS O D.K n).t j ∈ 𝔭) :
    summand (summand 𝔭 c k) c' k' = summand 𝔭 (c + c') k' := by
  have : tIdeal O D n (ends c k ∪ ends (c + c') k') ≤ 𝔭 := Ideal.span_le.2 (by
    rintro _ ⟨j, (h | h) | h | h, rfl⟩ <;> exact t j (by omega))
  ext r
  simp only [Ideal.mem_comap]
  rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 (this (subMap_subMap l l' r)), Ideal.Quotient.eq_zero_iff_mem]

theorem summand_self : summand 𝔭 0 n = 𝔭 := by
  have s : (sh 0 : Fin (n + 1) → Fin (n + 1)) = id := funext fun i => by simp [sh]
  have t (x : Fin n → 𝒰 O D.K n) : blockParameter₂ 0 n x = x := funext fun j => by simp [blockParameter₂]
  have e (x) (g : El n (𝒰 O D.K n)) : submatrixElement 0 n x g = g := by simp [submatrixElement, s, t]
  have m (a : Fin (n + 1) → 𝒰 O D.K n) (M : Mat n (𝒰 O D.K n)) (i : Fin (n + 1)) : (poly a %ₘ M.charpoly).coeff i = a i := by
    rw [(Polynomial.modByMonic_eq_self_iff M.charpoly_monic).2 (by rw [M.charpoly_degree_eq_dim, Fintype.card_fin]; exact Polynomial.degree_sum_fin_lt a)]
    simp [poly, Fin.val_inj]
  have : (uS O D.K n).sub 0 n = (uS O D.K n).map (AlgHom.id O _) := by simp only [Sol.sub, Loc.sub, Par.sub, s, t, e, m]; rfl
  rw [summand, subMap, this, Sol.hom_map]; rfl

theorem Clear.seed {𝔶 𝔰 : Ideal (𝒰 O D.K 0)} (h : Clear b 𝔶 S 𝔰) (hS : S.Large) : Seed b 𝔶 S 𝔰 := by
  have q := h.prime
  have so : sols O 0 S ≤ 𝔰 := le_sup_left.trans h.ge
  have := Smo.isCompleteNoetherianLocal_quotient_of_le so le_rfl q
  have lo := Summands₂.mk_local q.1
  have m (g) : ((uS O D.K 0).x g).y 0 0 - 1 ∈ maximalIdeal _ := by simpa [Sol.co, ElementCoordinate.val] using Summands₂.universalSolution_coord_mem (O := O) (D := D) (n := 0) (.x g (.y 0 0))
  refine ⟨h, fun κ η => ⟨q, nofun, ⟨((uS O D.K 0).x 1).y 0 0, fun e => by simpa using sub_mem (le_maximalIdeal q.1 e) (m 1), fun y => ?_⟩, ?_⟩⟩
  · rw [show ((uS O D.K 0).x 1).y 0 0 • y = y 0 0 • ((uS O D.K 0).x 1).y from Matrix.ext fun i j => by simp [Fin.eq_zero i, Fin.eq_zero j, mul_comm]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  have key {B : Type} [CommRing B] [IsDomain B] [IsCNL B] {P : Sol D.K 0 B} (s : IsSol S P) (z : (p : B) = 0) (m : ∀ g, (P.x g).y 0 0 - 1 ∈ maximalIdeal B) :
      ∃ x : ArtinAllFields.Pt ℤ_[p] (S.Tor 1) B, (∀ g i, x.chr (S.glob i (S.toCl g)) = (P.x g).y i i) ∧ S.IsSeedPt (RingHom.ker x) := by
    let χ : D.K.G →* Bˣ := MonoidHom.toHomUnits ⟨⟨fun g => (P.x g).y 0 0, by rw [s.rep.one]; rfl⟩, fun g h => by simp [s.rep.mul, triangularAlgebraMul, cst]⟩
    have hp : (p : B) ∈ maximalIdeal B := z ▸ zero_mem _
    have has : S.Has χ := S.has_of_adic _ hp m (isCont_char_iff.1 (((s.rep.cont (.y 0 0)).add (.const 1)).congr fun g => sub_add_cancel _ _))
      fun w a g b => Units.ext (congrArg (·.y 0 0) (s.unr g ⟨w, a, b⟩))
    have sm : Pt.Small p (S.sum fun _ : Fin 1 => χ) := ⟨_, inferInstance, hp, Fld.Lev.sum_sub_one_mem (fun _ => has) fun _ => m⟩
    have := sm.pComplete
    have hU := hS.toFull.ample.hypU
    refine ⟨Pt.ofChr (padicIntHom p B) (S.sum fun _ => χ), fun g i => ?_, RingHom.ker_isPrime _, sup_le (by simp [z])
      (iSup_le (Fld.Lev.ratios_sum hU _ (fun _ => has) (fun _ => m) ⊥).2), fun j h => by omega⟩
    rw [Pt.chr_ofChr _ sm, show S.glob i (S.toCl g) = S.emb i (S.sec (S.toCl g)) from rfl, Fld.Lev.sum_emb, hU.artin_section, S.desc_toCl has, Fin.eq_zero i]; rfl
  exact (key ((sols_le_ker (Ideal.Quotient.mkₐ O 𝔰)).1 fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (so m)) (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 h.p_mem)
    fun g => by simpa using mt (lo.1 _) (m g)).imp fun x e => ⟨e.1, e.2, fun i j h => by omega, fun _ ⟨_, _, _, _⟩ => by omega⟩

theorem Foot.summand (h : Foot (c + b) 𝔶 S 𝔰) (l : c + k ≤ n) : Foot b (RankInduction₂.summand 𝔶 c k) S (RankInduction₂.summand 𝔰 c k) := 
  have ⟨y, w, m, s⟩ := h.sep
  ⟨⟨h.prime.comap _, ClearPoints.diag_summand l h.ge, Ideal.comap_mono h.le, fun v i j ne => by
    simpa only [Ideal.mem_comap, map_sub, map_mul, FlaggedLoci.map_epow, ClearPoints.sub_δ l] using h.avoids v ((Summands₂.sh_inj l).ne ne)⟩,
    RankInduction₂.summand y c k, ⟨w.1.comap _, Ideal.comap_mono w.2, Ideal.comap_mono w.3⟩, by simpa using m, ClearPoints.sep_summand l s⟩

theorem codim_le_sat {R : Type} [CommRing R] {I 𝔭 : Ideal R} (q : 𝔭.IsPrime) (l : I ≤ 𝔭) : codim I 𝔭 ≤ codim (sat I 𝔭) 𝔭 := by
  have e {I} (l : I ≤ 𝔭) : codim I 𝔭 = Order.height (⟨⟨𝔭, q⟩, l⟩ : PrimeSpectrum.zeroLocus (I : Set R)) := by
    rw [← Order.height_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus.symm]
    exact PrimeSpectrum.height_eq_orderHeight (I.primeSpectrumQuotientOrderIsoZeroLocus.symm ⟨⟨𝔭, q⟩, l⟩)
  rw [e l, e (sat_le q l le_rfl), ← WithBot.coe_le_coe, Order.height_eq_krullDim_Iic, Order.height_eq_krullDim_Iic]
  exact Order.krullDim_le_of_strictMono (fun x => ⟨⟨x.1.1, sat_le x.1.1.2 x.1.2 x.2⟩, x.2⟩) fun _ _ h => h

structure Has (𝔜 : Chain O A) (a : ℕ) (𝔶 : Ideal (𝒰 O D.K n)) : Prop where
  base : IsBase A 𝔶
  akin : Akin A 𝔶 (𝔜.pt a n)

theorem has_pt (𝔜 : Chain O A) (a n) : Has 𝔜 a (𝔜.pt a n) :=
  have y := 𝔜.base a n
  ⟨y, y.level.imp fun _ h => ⟨_, y.prime, h, le_inf le_rfl le_rfl⟩⟩

variable {𝔜 : Chain O A} {a : ℕ} (h : Has 𝔜 a 𝔶)
include h

theorem Has.summand (l : c + k ≤ n) : Has 𝔜 (a + c) (RankInduction₂.summand 𝔶 c k) :=
  ⟨h.base.summand l, Akin.trans ((𝔜.base a n).summand l) (h.akin.summand l) (𝔜.akin a n c k l)⟩

theorem Has.locus_eq {𝔠 : Cond D.K} (s : 𝔠.Std n b) : ∀ᶠ S in high A, 𝔠.locus 𝔶 S = 𝔠.locus (𝔜.pt a n) S :=
  high_le ((h.akin.locus_eq h.base (𝔜.base a n)).mono fun _ e => e 𝔠 b s)

end ArtinAllFields.EF.RankInduction₂.Purity₃
