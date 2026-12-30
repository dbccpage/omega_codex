import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.SheetLemmas.Unramified
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.SheetLemmas.InertiaBasis
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GaloisLoci
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Ex.SheetLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient Function
variable {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {n b : ℕ} {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}

theorem ideal_mono {𝔠 𝔠' : Cond D.K} (wt : ∀ v i h, 𝔠.wt v i = some h → 𝔠'.wt v i = some h) (z : 𝔠.zero ⊆ 𝔠'.zero) (cu : 𝔠.cut = 𝔠'.cut) (t : 𝔠.tie ⊆ 𝔠'.tie) (m : 𝔠.modp → 𝔠'.modp) :
    𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔠'.ideal O (uS O D.K n).toLoc := Ideal.span_mono fun _ (h : 𝔠.Eqn O _ _) => by
  induction h with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h (wt _ _ _ a) b
  | zero j h => exact .zero j (z h)
  | cut v g i k h => exact .cut v g i k (cu ▸ h)
  | half v g i k a b => exact .half v g i k (t a) b
  | tie v g i k a => exact .tie v g i k (t a)
  | modp a b c => exact .modp a (m b) c

theorem ideal_wt (wt : WildPrime D.K → _) : Cond.ideal O { wt } (uS O D.K n).toLoc = Cond.ideal O {} (uS O D.K n).toLoc ⊔ (relWt O n { wt }).map (data O _ n) := by
  refine le_antisymm (Ideal.span_le.2 fun _ (h : Cond.Eqn O _ _ _) => ?_) (sup_le (ideal_mono nofun le_rfl rfl le_rfl id) (Ideal.map_le_of_le_comap (Ideal.span_le.2 ?_)))
  · have l {r I} (h : Cond.Eqn O {} (uS O D.K n).toLoc r) := Ideal.mem_sup_left (T := I) h.mem
    induction h with
    | w => exact l .w
    | tri v g i k h => exact l (.tri v g i k h)
    | chr v g i => exact l (.chr v g i)
    | tors v g j h => exact l (.tors v g j h)
    | wt v g i h a b => rw [← data_wt]; exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨v, g, i, h, a, b, rfl⟩))
    | cut v g i k h => exact l (.cut v g i k h)
    | zero _ h | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => exact h.elim
  · rintro _ ⟨v, g, i, h, a, b, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, data_wt]
    exact Cond.Eqn.mem (.wt v g i h a b)

variable (U : IsUnobstructed₃ 𝔶 S)
include U

theorem at_sheet : Cond.At {} 𝔶 := U.at_of_std (b := n + 1) ⟨fun v i l => (if_neg fun h => by omega).symm, fun _ => False.elim⟩

theorem rel₀_le : rel₀ O n S ≤ hecke (Cond.locus {} 𝔶 S) :=
  le_sup_left.trans <| le_sup_left.trans <| (rels_le (b := 0)).trans <| Ideal.comap_mono <| (blockTriangularIdeal_le_all _).trans (U.nice (at_sheet U)).ge

theorem at_blk (σ : CharacterOrdering D n) (b) : (σ.blk b).At 𝔶 ∧ Cond.locus {} 𝔶 S ≤ (σ.blk b).locus 𝔶 S := by
  suffices a : (σ.blk b).At 𝔶 from ⟨a, locus_mono (le_sup_left.trans (ideal_wt _).ge) le_rfl U U (at_sheet U).1 a⟩
  refine ⟨σ.valid b, (ideal_wt _).trans_le (sup_le (at_sheet U).le (Ideal.map_le_of_le_comap (Ideal.span_le.2 ?_)))⟩
  rintro _ ⟨v, g, i, h, a, -, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, data_wt]
  have d : (uS O D.K n).δ v g i - 1 ∈ core O n D S := Ideal.mem_sup_right (Ideal.subset_span ⟨v, by simp only [dif_pos i.2] at a; exact (FlaggedLoci.blk_wt.1 a).1.1, g, i, rfl⟩)
  have := U.ge (sub_mem d (FlaggedLoci.mem_core (.modp _ trivial (FlaggedLoci.eps_mem (O := O) g.1 h))))
  rwa [map_sub, map_one, sub_sub_sub_cancel_right] at this

theorem sat_sup_relWt {A : D.Cls} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) [IsNoetherianRing (_ ⧸ hecke (Cond.locus {} 𝔶 S))] {σ : CharacterOrdering D n} (h : Inner ((σ.blk b).locus 𝔶 S) 𝔭 𝔶) :
    sat (hecke (Cond.locus {} 𝔶 S) ⊔ relWt O n (σ.blk b)) (hecke 𝔭) = hecke ((σ.blk b).locus 𝔶 S) := by
  obtain ⟨a, le⟩ := at_blk U σ b
  have e : (σ.blk b).all O n S = Cond.all O n {} S ⊔ (relWt O n (σ.blk b)).map (data O _ n) := (congrArg _ (ideal_wt _)).trans (sup_assoc ..).symm
  have w := le_sup_right.trans (e.ge.trans (U.nice a).ge)
  have i : Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 := { h with ge := le.trans h.ge }
  refine ((Inner.smooth y hS U (at_sheet U) rfl i).2.sup (Ideal.le_comap_of_map_le (w.trans h.ge))).comap_sat.symm.trans (congrArg _ ?_)
  exact le_antisymm (sat_le (U.nice a).prime (sup_le le w) h.ge) ((U.sat_eq a h.toNice).ge.trans (sat_mono (e.trans_le (sup_le_sup_right (U.nice (at_sheet U)).ge _)) le_rfl))

theorem exists_clear (b) : ∃ 𝔵 : Ideal _, 𝔵.IsPrime ∧ hecke ((RankInduction₂.blk D b).diag.locus 𝔶 S) ≤ 𝔵 ∧ (p : 𝕋 O D.K n) ∈ 𝔵 ∧
    ∀ (v : WildPrime D.K) (I J : Finset (Fin (n + 1))), (∃ i ∈ J, i ∉ I ∧ b + 2 * D.b < i) → ∃ g : Dec v.1, g.1.1 ∈ v.1.place.I ∧ ∏ i ∈ I, (uT O D.K n).δ v g i - ∏ i ∈ J, (uT O D.K n).δ v g i ∉ 𝔵 := by
  have a (P) : Cond.At (.diag { RankInduction₂.blk D b with modp := P }) 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ => False.elim⟩
  refine ⟨_, (U.nice (a True)).prime.comap (data O _ n), Ideal.comap_mono (locus_mono ?_ le_rfl U U (a False).1 (a True)), ?_, fun v I J ⟨i, m, no, lt⟩ => ?_⟩
  · exact ideal_mono (fun _ _ _ => id) le_rfl rfl le_rfl False.elim
  · rw [Ideal.mem_comap, map_natCast]; exact (U.p_mem (a True)).2 trivial
  obtain ⟨ν, g, h, one⟩ := Purity₃.ClearPoints.exists_inertial v
  refine ⟨g, h.1, fun k => no ((Purity₃.ClearPoints.mem_iff U (a True) rfl ν one (fun w => ?_) ?_).2 m)⟩
  · obtain ⟨_, x⟩ := Option.ne_none_iff_exists'.1 w
    have := ((FlaggedLoci.blk_wt (b := b)).1 x).1.2
    omega
  · have e (i) : data O D.K n ((uT O D.K n).δ v g i) = (uS O D.K n).δ v g i := congrArg (·.δ v g i) (map_data (O := O) (F := D.K) (n := n))
    simpa only [Ideal.mem_comap, map_sub, map_one, map_prod, e] using k

theorem exists_relWt_generators (_ : IsNoetherianRing (_ ⧸ hecke (Cond.locus {} 𝔶 S))) (h : Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶) [IsNoetherianRing B] {κ : 𝕋 O D.K n →+* B} (s : Surjective κ)
    (z : rel₀ O n S ≤ RingHom.ker κ) (𝔠 : Cond D.K) : ∃ (m : ℕ) (t : Fin m → 𝕋 O D.K n) (d : Fin m → Tan (mkₐ O (hecke 𝔭)) (hecke (Cond.locus {} 𝔶 S))),
      (∀ k, ∃ v g i h, t k = (uT O D.K n).δ v g i - epow O g.1 h) ∧ (relWt O n 𝔠).map κ = .span (Set.range fun k => κ (t k)) ∧ (Matrix.of fun i k => (d i).1 (t k)).det ≠ 0 := by
  have q := h.prime
  have := U.isCompleteNoetherianLocal_locus (at_sheet U)
  obtain ⟨C, _, _, _, _, _, f, _, ker⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra O C) (_ : IsDomain C) (_ : CharZero C) (_ : IsCNL C) (f : 𝒰 O D.K n →ₐ[O] C),
      IsLocalHom f ∧ RingHom.ker f = 𝔭 := ⟨_ ⧸ 𝔭, _, _, inferInstance, charZero q h.char, Smo.isCompleteNoetherianLocal_quotient_of_le h.ge le_rfl q, mkₐ O _, FlaggedLoci.local_mk _, Ideal.mk_ker⟩
  choose r γ hγ using exists_inert (D := D)
  let X := Σ v, Fin (r v) × {i : Fin (n + 1) // (𝔠.wt v i).isSome}
  let t (x : X) := (uT O D.K n).δ x.1 (γ _ x.2.1) x.2.2 - epow O (γ _ x.2.1).1 (Option.get _ x.2.2.2)
  have ex (x) : ∃ d : Tan (mkₐ O (hecke 𝔭)) (hecke (Cond.locus {} 𝔶 S)), d.1 (t x) ≠ 0 ∧ ∀ y ≠ x, d.1 (t y) = 0 := by
    obtain ⟨v, a, i⟩ := x
    obtain ⟨ν, hν⟩ := (hγ v).dual a
    obtain ⟨d, hd, e⟩ := exists_move U (at_sheet U) h.toNice f ker (Pi.mulSingle v ν) i
    have := Rep.local_comp f (data O D.K n)
    obtain ⟨d', ne, k⟩ := descend (f := f.comp (data O D.K n)) (𝔮 := hecke 𝔭) (congrArg hecke ker) (Ideal.comap_mono h.ge) hd (t := t ⟨v, a, i⟩) ((e ..).not.2 (by simp [hν]))
    refine ⟨d', ne, fun ⟨w, b, j⟩ x => k _ ((e ..).2 fun e => ?_)⟩
    rcases eq_or_ne w v with rfl | ne
    · obtain rfl : j = i := Subtype.ext e
      simpa using (hν b).2 fun e => x (by rw [e])
    · simp [ne]
  choose d ne off using ex
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  refine ⟨m, fun k => t (e.symm k), fun k => d (e.symm k), fun _ => ⟨_, _, _, _, rfl⟩, le_antisymm (Ideal.map_le_of_le_comap (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_), ?_⟩
  · rintro _ ⟨v, g, i, k, w, m, rfl⟩
    refine (hγ v).wt_mem m _ (isNoetherianRing_of_ringEquiv _ (RingEquiv.ofBijective _ ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective s⟩).symm)
      (z.trans (Ideal.ker_le_comap _)) fun a => Ideal.mem_comap.2 (Ideal.subset_span ⟨e ⟨v, a, i, by rw [w]; rfl⟩, ?_⟩)
    beta_reduce
    rw [e.symm_apply_apply]
    simp only [t, w, Option.get_some]
  · rintro _ ⟨k, rfl⟩
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, _, _, _, (Option.some_get (e.symm k).2.2.2).symm, (hγ _).mem _, rfl⟩)
  · rw [Matrix.det_of_upperTriangular fun i k lt => by exact off _ _ (e.symm.injective.ne lt.ne)]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => ne _

end ArtinAllFields.EF.RankInduction₂.Ex.SheetLemmas
