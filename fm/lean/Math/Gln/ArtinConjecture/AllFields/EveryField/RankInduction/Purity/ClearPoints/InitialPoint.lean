import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {O B C : Type} [CommRing O] [IsScal p O] {D : Setting p} {n c k : ℕ} {S : D.K.Lev} [CommRing B] [CommRing C]

theorem interval (l : c + k ≤ n) : ∃ φ : S.Tor (k + 1) →ₜ* S.Tor (n + 1), (∀ i a, φ (S.emb i a) = S.emb (sh c i) a) ∧ ∀ (𝔰 : Ideal (S.𝔸 ℤ_[p] (n + 1))) 𝔱,
    𝔱 = 𝔰.comap (Iwasawa.push ℤ_[p] φ) → S.IsSeedPt 𝔰 ∧ S.IsChain (S.ratios 𝔰) ∧ S.IsRegularPt 𝔰 → S.IsSeedPt 𝔱 ∧ S.IsChain (S.ratios 𝔱) ∧ S.IsRegularPt 𝔱 := by
  have inj := Summands₂.sh_inj l
  obtain ⟨φ, ext⟩ : ∃ φ : S.Tor (k + 1) →ₜ* S.Tor (n + 1), ∀ a b, (∀ i, a i = b (sh c i)) → (∀ j, (∀ i : Fin (k + 1), sh c i ≠ j) → b j = 1) → φ a = b := by
    refine ⟨⟨.mk' (fun a j => ∏ i with sh c i = j, a i) fun _ _ => funext fun _ => Finset.prod_mul_distrib,
      continuous_pi fun j => show Continuous fun a : Fin (k + 1) → S.H => ∏ i with sh c i = j, a i by fun_prop⟩, fun a b x y => funext fun j => ?_⟩
    change ∏ i with sh c i = j, a i = _
    by_cases! h : ∃ i : Fin (k + 1), sh c i = j
    · obtain ⟨i, rfl⟩ := h; simp [inj.eq_iff, x, Finset.prod_filter]
    · simp [h, y j h]
  have em (i a) : φ (S.emb i a) = S.emb (sh c i) a := ext (Pi.mulSingle i a) (Pi.mulSingle (sh c i) a) (by simp [Pi.mulSingle_apply, inj.eq_iff])
    fun j h => by simp [(h i).symm]
  refine ⟨φ, em, ?_⟩
  rintro 𝔰 _ rfl ⟨se, ch, re⟩
  have ra (i j) : S.ratios (𝔰.comap (Iwasawa.push ℤ_[p] φ)) i j = S.ratios 𝔰 (sh c i) (sh c j) := by
    have : φ.comp (S.glob i / S.glob j) = S.glob (sh c i) / S.glob (sh c j) := DFunLike.ext _ _ fun a =>
      show φ (S.emb i (S.sec a) / S.emb j (S.sec a)) = S.emb _ (S.sec a) / S.emb _ (S.sec a) by rw [map_div, em, em]
    rw [ratios, ratios, ← this, ← Pt.pull_pull]; rfl
  have va (i : Fin (k + 1)) := FlaggedLoci.sh_val i l
  have lt {i j : Fin (k + 1)} (h : i < j) : (sh c i : Fin (n + 1)) < sh c j := by rw [Fin.lt_def, va, va]; omega
  have ch' (i j : Fin (k + 1)) (e : i.1 + 1 = j.1) := ch (sh c i) (sh c j) (by rw [va, va]; omega)
  obtain ⟨e1, e2⟩ := eis_le_iff.1 se.eis_le
  refine ⟨⟨se.prime.comap _, eis_le_iff.2 ⟨by simpa using e1, fun i a m => by simpa [em] using e2 (sh c i) a m⟩, fun j pos => ?_⟩,
    fun i j e => (ra i j).ge (ch' i j e), fun I ⟨r, r0, rN, e⟩ le u v => ?_⟩
  · obtain ⟨i, e⟩ : ∃ i : Fin (k + 1), i.1 + 1 = j.1 := ⟨⟨j - 1, by omega⟩, Nat.sub_add_cancel pos⟩
    obtain ⟨_, -, li, u⟩ := se.seed (sh c j) (by rw [va]; omega)
    obtain rfl := u (sh c i) (lt (by omega)) (ch' i j e)
    exact ⟨i, by omega, by rwa [ra], fun m h z => inj (u _ (lt h) ((ra _ _).le z))⟩
  refine Finset.map_injective ⟨_, inj⟩ (re (fun v => (I v).map ⟨_, inj⟩) ⟨r, r0, by omega, fun v => (Finset.card_map _).trans (e v)⟩ ?_ u v)
  have k (a) : φ (S.torusElementOfFamily I a) = S.torusElementOfFamily (fun v => (I v).map ⟨_, inj⟩) a := ext _ _ (by simp [torusElementOfFamily, inj.eq_iff]) fun j h => by simp [torusElementOfFamily, h]
  simpa only [famIdeal, Sd.map_augIdeal, Set.image_image, k] using Ideal.map_le_iff_le_comap.2 le

theorem descend {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [IsCNL B] [IsCNL C] (ι : B →+* C) [IsLocalHom ι] (inj : Function.Injective ι)
    (hp : (p : B) = 0) (x : ArtinAllFields.Pt ℤ_[p] Γ C) (h : ∀ a, ∃ b, residue B b = 1 ∧ ι b = x.chr a) : ∃ y : ArtinAllFields.Pt ℤ_[p] Γ B, y.map ι = x := by
  choose b r e using h
  let η : Γ →* Bˣ := MonoidHom.toHomUnits ⟨⟨b, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩
  have m (a) : b a - 1 ∈ maximalIdeal B := (residue_eq_zero_iff _).1 (by simp [r])
  have s : Pt.Small p η := ⟨_, inferInstance, by simp [hp], m⟩
  have s' : Pt.Small p x.chr := ⟨maximalIdeal C, inferInstance, by rw [← map_natCast ι, hp]; simp, fun a => by simpa only [map_sub, e, map_one] using map_nonunit ι _ (m a)⟩
  have := s.pComplete
  refine ⟨Pt.ofChr (padicIntHom p B) η, (Pt.ofChr_eq _ s' (fun a => ?_) fun a => (congrArg ι (Pt.ofChr_of _ s a)).trans (e a)).trans (x.ofChr_chr s')⟩
  obtain ⟨t, h⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 a)
  rw [eq_add_of_sub_eq h]; simp [show (p : C) = 0 by rw [← map_natCast ι, hp, map_zero]]

theorem spans_exact {G : Type} {f : G → Mat n B} {𝔭 : Ideal B} (q : 𝔭.IsPrime) : SpansAt f ⊤ 𝔭 → ∃ u ∉ 𝔭, ∀ y, u • y ∈ Submodule.span B (Set.range f) := by
  rintro ⟨u, n', h⟩
  generalize Submodule.span B (Set.range f) = N at *
  suffices ⟨𝔭, q⟩ ∉ Module.support B (_ ⧸ N) by
    obtain ⟨u, a, b⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 this)
    exact ⟨u, b, fun y => (Submodule.Quotient.mk_eq_zero N).1 (Module.mem_annihilator.1 a (N.mkQ y))⟩
  refine fun m => n' (Module.annihilator_le_of_mem_support ((Module.support_quotient (M := _ ⧸ N) 𝔭).ge ⟨m, fun _ => id⟩) (Module.mem_annihilator.2 ?_))
  refine (Submodule.mkQ_surjective _).forall.2 (N.mkQ_surjective.forall.2 fun y => (Submodule.Quotient.mk_eq_zero _).2 ?_)
  simpa [-Submodule.mem_map, -Ideal.smul_top_eq_map, Submodule.map_smul''] using Submodule.mem_map_of_mem (f := N.mkQ) (h y trivial)

theorem seedAt_summand {𝔰 : Ideal (𝒰 O D.K n)} (hS : S.Large) (l : c + k ≤ n) {κ η κ' η'} (h : Sh.IsSeedAt S ⟨(uS O D.K n).t, (uS O D.K n).x, κ, η⟩ 𝔰)
    (s : sols O n S ≤ 𝔰) (hp : (p : 𝒰 O D.K n) ∈ 𝔰) : Sh.IsSeedAt S ⟨(uS O D.K k).t, (uS O D.K k).x, κ', η'⟩ (summand 𝔰 c k) := by
  have q := h.prime
  have e (g i j) : subMap O D.K n c k (((uS O D.K k).x g).y i j) = ((uS O D.K n).x g).y (sh c i) (sh c j) := congrArg (fun P => (P.x g).y i j) (map_subMap (O := O) l)
  refine ⟨inferInstance, fun j => ?_, spans_exact inferInstance (Summands₂.spansAt_sub (subMap O D.K n c k).toRingHom l e
    (h.span.imp fun _ h => ⟨h.1, fun y _ => Submodule.mem_sup_left (h.2 y)⟩)), ?_⟩
  · have : subMap O D.K n c k ((uS O D.K k).t j) = (uS O D.K n).t ⟨c + j, by omega⟩ := 
      Eq.trans (b := blockParameter₂ c k (uS O D.K n).t j) (congrArg (·.t j) (map_subMap (O := O) (D := D) l)) (by rw [blockParameter₂, dif_pos])
    exact Ideal.mem_comap.2 (this ▸ h.t _)
  obtain ⟨x, ch, se⟩ := h.seed
  obtain ⟨φ, em, key⟩ := interval (S := S) l
  have := Smo.isCompleteNoetherianLocal_quotient_of_le s le_rfl q
  have := Smo.isCompleteNoetherianLocal_quotient_of_le (J := summand 𝔰 c k) ((sols_le_summand l).trans (Ideal.comap_mono (sup_le s (Ideal.span_le.2 (Set.image_subset_iff.2 fun j _ => h.t j))))) le_rfl inferInstance
  obtain ⟨ι, inj, mk⟩ : ∃ ι : 𝒰 O D.K k ⧸ summand 𝔰 c k →+* 𝒰 O D.K n ⧸ 𝔰, Function.Injective ι ∧ ∀ r, ι (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (subMap O D.K n c k r) :=
    ⟨Ideal.quotientMap 𝔰 (subMap O D.K n c k).toRingHom le_rfl, Ideal.quotientMap_injective, fun _ => rfl⟩
  have : IsLocalHom ι := ⟨Ideal.Quotient.mk_surjective.forall.2 fun r u => (((Summands₂.mk_local q.1).1 _ (by rwa [mk] at u)).of_map (subMap O D.K n c k) r).map _⟩
  obtain ⟨y, hy⟩ := descend ι inj (by rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; simpa using hp) (x.pull φ) fun a => by
    have (i : Fin (k + 1)) : ∃ g, (x.pull φ).chr (Pi.mulSingle i (a i)) = x.chr (S.glob (sh c i) (S.toCl g)) := by
      obtain ⟨g, e⟩ : ∃ g, S.toCl g = S.art (a i) := toCl_surjective _ _ _
      have := x.augIdeal_le_ker.1 ((IU_le_eis_ideal (sh c i)).trans se.1.eis_le) _ ⟨a i / S.sec (S.toCl g), show S.art _ = 1 by
        rw [map_div, hS.toFull.ample.hypU.artin_section, e, div_self'], rfl⟩
      rw [map_div, map_div, div_eq_one, ← em, ← Pt.chr_pull] at this
      exact ⟨g, this⟩
    choose g hg using this
    refine ⟨∏ i, Ideal.Quotient.mk _ (((uS O D.K k).x (g i)).y i i), (map_prod ..).trans (Finset.prod_eq_one fun i _ => ?_), ?_⟩
    · rw [← sub_eq_zero, ← map_one (residue _), ← map_sub, residue_eq_zero_iff]
      simpa [Sol.co, ElementCoordinate.val] using mt ((Summands₂.mk_local (I := summand 𝔰 c k) Ideal.IsPrime.ne_top').1 _) (Summands₂.universalSolution_coord_mem (.x (g i) (.y i i)))
    · conv_rhs => rw [← Finset.univ_prod_mulSingle a]
      simp only [map_prod, Units.coe_prod, hg, ch, mk, e]; rfl
  refine ⟨y, fun g i => inj ?_, key (RingHom.ker x) _ (Ideal.ext fun r => (map_eq_zero_iff ι inj).symm.trans (DFunLike.congr_fun hy r).congr_left) se⟩
  simp only [GPt.χ, mk, e]
  exact (congrArg (fun x : ArtinAllFields.Pt _ _ _ => (x.chr (S.emb i (S.sec (S.toCl g)))).1) hy).trans (by simp only [Pt.chr_pull, em]; exact ch g _)

end ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
