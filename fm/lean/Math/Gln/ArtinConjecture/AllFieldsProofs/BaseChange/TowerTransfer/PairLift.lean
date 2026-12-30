import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerTransfer.SmoothBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerTransfer.Unramified

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.KummerDualityUnramified
open ArtinSoluble ArtinSoluble.DiscreteCohomology Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S S₀ : F.Lev}

theorem mem_add {F : Fld E} {S : F.Lev} {v w : Place p} :
    v ∈ S.add w ↔ v ∈ S ∨ ∃ g ∈ F.G, g • w = v := Iff.rfl

theorem map_conj {η : F.G → ZMod p} (ha : ∀ a b, η (a * b) = η a + η b) (g x : F.G) : η (g * x * g⁻¹) = η x := by
  have z : η 1 = 0 := by simpa using ha 1 1
  rw [ha, ha, add_right_comm, ← ha, mul_inv_cancel, z, zero_add]

theorem bar_mem_homs {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) : bar η ∈ S.homs (ZMod p) :=
  ⟨fun a b => by simp only [bar]; rw [h.1, map_add], fun g hg => by simp only [bar]; rw [h.2 g hg, map_zero]⟩

theorem pair_lift (le : F' ≤ F) (h0 : S₀ ≤ S) (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) (hS₀ : S₀.HasSplitArtinAndInjectiveUnits)
    {ψ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n : ℕ} (mem_iff : ∀ g : F.G, (g : 𝔾 p) ∈ F'.G ↔ (p : ℤ_[p]) ^ n ∣ ψ g)
    (eq : ∀ g, (p : ℤ_[p]) ^ n * ψ' g = ψ (Fld.res le g)) (hψ : ψ ∈ S₀.homs ℤ_[p])
    (hd : F'.dε = F.dε ∘ Fld.res le) (hq0 : F'.q = F.q) (hvan : ∀ w ∈ S, w ∉ S₀ → Van ψ w)
    {h : F.G} {q q' : Marked p} {η : F.G → ℤ_[p]} (hP : IsPair S₀ h q q' η) (hqS : q.w ∈ S) (hqS' : q'.w ∈ S) :
    η ∈ S.homs ℤ_[p] ∧ ∃ η' ∈ {η' ∈ (S.above le).homs ℤ_[p] | ∀ w ∈ S.above le, Van ψ' w ∨ Van η' w},
      η' ∈ (S.above le).homs ℤ_[p] ∧ ∃ a ∈ (S.above le).U, (S.above le).kummerClass a = bar η' ∧
        S.kummerClass ((S.above le).mapH S le a) = bar η := by
  classical
  have hψp := (Lev.mem_homs_padic _).1 hψ
  have conj0 : ∀ g x : F.G, ψ (g * x * g⁻¹) = ψ x := fun g x => by
    have z : ψ 1 = 0 := by simpa using hψp.1 1 1
    rw [hψp.1, hψp.1, add_right_comm, ← hψp.1, mul_inv_cancel, z, zero_add]
  have hN : ∀ g ∈ F.G, ∀ x : 𝔾 p, g * x * g⁻¹ ∈ F'.G ↔ x ∈ F'.G := fun g hg x => by
    by_cases hx : x ∈ F.G
    · refine ((mem_iff ((⟨g, hg⟩ : F.G) * ⟨x, hx⟩ * (⟨g, hg⟩ : F.G)⁻¹)).trans ?_).trans (mem_iff ⟨x, hx⟩).symm
      rw [conj0]
    · refine iff_of_false (fun a => hx ?_) (fun a => hx (le a))
      have := F.G.mul_mem (F.G.mul_mem (F.G.inv_mem hg) (le a)) hg
      simpa [mul_assoc] using this
  have zero_mem : ∀ g : F.G, ψ g = 0 → (g : 𝔾 p) ∈ F'.G := fun g hg => (mem_iff g).2 (by rw [hg]; exact dvd_zero _)
  have hd1 : q.w ∉ S₀ := hP.fst.notMem
  have hd2 : q'.w ∉ S₀.add q.w := hP.snd.notMem
  have hD : q.w.D ≤ F'.G := fun x hx => zero_mem ⟨x, hP.fst.one hx⟩ (hvan _ hqS hd1 _ hx)
  have hD' : q'.w.D ≤ F'.G := fun x hx =>
    zero_mem ⟨x, hP.snd.one hx⟩ (hvan _ hqS' (fun a => hd2 (.inl a)) _ hx)
  have new1 : IsNew (S₀.above le) q :=
    ⟨hP.fst.deep.of_split le (inf_le_left.trans hD), hD, hP.fst.tame, hd1⟩
  have new2 : IsNew ((S₀.above le).add q.w) q' :=
    ⟨hP.snd.deep.of_split le (inf_le_left.trans hD'), hD', hP.snd.tame, fun a => hd2 <| by
      rcases mem_add.1 a with a | ⟨g, hg, e⟩
      exacts [.inl a, mem_add.2 (.inr ⟨g, le hg, e⟩)]⟩
  have heps : ∀ g : F'.G, F'.ε g = F.ε (Fld.res le g) := fun g => Units.ext <| by
    rw [F'.ε_eq, F.ε_eq, hq0, hd]; rfl
  let ι : F'.G →* F.G := Subgroup.inclusion le
  have hK : clKer F.G S₀.set ≤ (F'.ε.ker).map ι := fun g hg =>
    ⟨⟨g, zero_mem g (hψ.2 g hg)⟩, MonoidHom.mem_ker.2 ((heps _).trans (S₀.has_ε g hg)), rfl⟩
  obtain ⟨h', hh', eh⟩ : h ∈ (⁅F'.ε.ker, F'.ε.ker⁆).map ι := by
    rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono hK hK hP.mem
  have eh' : (h' : 𝔾 p) = h := congrArg Subtype.val eh
  have hram : ramKer F'.G S₀.set = ramKer F.G S₀.set := ramKer_eq S₀.isLevel.stable le fun w hw x hx =>
    zero_mem ⟨x, hx.2⟩ (hψp.2.2 w hw _ hx.1)
  have hfr : (q.φ * h')⁻¹ * q'.φ ∈ ramKer F'.G (S₀.above le).set := by
    rw [eh']; exact hram.symm ▸ hP.frob
  obtain ⟨η', hη', van', tau, tau'⟩ := exists_pair_hom new1 new2 hh' hfr
  have hT'' : ((S₀.above le).add q.w).add q'.w ≤ S.above le := fun w hw => by
    rcases mem_add.1 hw with hw | ⟨g, hg, rfl⟩
    · rcases mem_add.1 hw with hw | ⟨g, hg, rfl⟩
      exacts [h0 hw, (S.smul_mem_iff (le hg)).2 hqS]
    · exact (S.smul_mem_iff (le hg)).2 hqS'
  have hT : (S₀.add q.w).add q'.w ≤ S := fun w hw => by
    rcases mem_add.1 hw with hw | ⟨g, hg, rfl⟩
    · rcases mem_add.1 hw with hw | ⟨g, hg, rfl⟩
      exacts [h0 hw, (S.smul_mem_iff hg).2 hqS]
    · exact (S.smul_mem_iff hg).2 hqS'
  have hηS := Lev.homs_mono _ hT hP.hom
  have hη'S := Lev.homs_mono _ hT'' hη'
  refine ⟨hηS, η', ⟨hη'S, fun w hw => ?_⟩, hη'S, ?_⟩
  · by_cases h1 : w ∈ S₀
    · exact .inr (van' w h1)
    · refine .inl fun g hg => ?_
      have := eq g
      rw [hvan w hw h1 _ hg] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))
  obtain ⟨a, ha, ka⟩ := kummerClass_surjective_of_hypU hS' (bar_mem_homs hη'S)
  refine ⟨a, ha, ka, ?_⟩
  set b := (S.above le).mapH S le a with hb_def
  have hb : b ∈ S.U := by
    rw [Lev.mem_U, (S.above le).art_mapH_eq_map_art S le rfl, (S.above le).mem_U.1 ha, map_one]
  have hηb := bar_mem_homs hηS
  have kb : S.kummerClass b ∈ S.homs (ZMod p) := (isKummer_kummerClass_of_hypU hS hb).1
  have hθ : S.kummerClass b - bar η ∈ S.homs (ZMod p) := Submodule.sub_mem _ kb hηb
  have hc := ((Lev.mem_homs_zmod _).1 hθ).1
  have out' : ∀ v, v ∉ ((S₀.above le).add q.w).add q'.w → ∀ x : F'.G, (x : 𝔾 p) ∈ v.I → bar η' x = 0 :=
    fun v hv x hx => by simp only [bar]; rw [((Lev.mem_homs_padic _).1 hη').2.2 v hv x hx, map_zero]
  have out : ∀ v, v ∉ (S₀.add q.w).add q'.w → ∀ x : F.G, (x : 𝔾 p) ∈ v.I → bar η x = 0 :=
    fun v hv x hx => by simp only [bar]; rw [((Lev.mem_homs_padic _).1 hP.hom).2.2 v hv x hx, map_zero]
  have atτ : ∀ {r : Marked p}, r.IsDeep F.G → r.w.D ≤ F'.G → r.w.tame r.τ = 1 → r.w ∈ S → ∀ e : ℤ_[p],
      (∀ x : F'.G, (x : 𝔾 p) = r.τ → η' x = e) → (∀ x : F.G, (x : 𝔾 p) = r.τ → η x = e) →
      (∀ g ∈ F.G, (¬ ∃ g' ∈ F'.G, g' • r.w = g • r.w) → g • r.w ∉ ((S₀.above le).add q.w).add q'.w) →
      ∀ g ∈ F.G, ∀ x : F.G, (x : 𝔾 p) ∈ (g • r.w).I → (S.kummerClass b - bar η) x = 0 := by
    intro r hr hrD ht hrS e he' he hno g hg x hx
    obtain ⟨τ, hτ⟩ : ∃ τ : F.G, (τ : 𝔾 p) = r.τ := ⟨⟨_, hr.isTau.1.2⟩, rfl⟩
    have h1 : S.kummerClass b τ = PadicInt.toZMod e := kummer_norm_inertia_eq le hS hS' hr hrD hN ht hrS ha hτ
      (fun y hy => by rw [ka]; simp only [bar]; rw [he' y hy])
      (fun g hg hne y hy => by rw [ka]; exact out' _ (hno g hg hne) y (by rw [hy]; exact Place.conj_mem_I_smul.2 hr.isTau.1.1))
    have h2 : (S.kummerClass b - bar η) τ = 0 := by
      simp only [Pi.sub_apply, bar]; rw [h1, he τ hτ, sub_self]
    have hcl : IsClosed ((fun y : F.G => (y : 𝔾 p)) '' {y | (S.kummerClass b - bar η) y = 0}) :=
      (F.K.isClosed.isClosedEmbedding_subtypeVal).isClosedMap _ (isClosed_singleton.preimage ((Lev.mem_homs_zmod _).1 hθ).2.1)
    let H : Subgroup (𝔾 p) :=
      ((AddMonoidHom.mk' (fun y : Additive F.G => (S.kummerClass b - bar η) (Additive.toMul y)) fun u v => hc _ _).toMultiplicativeRight.ker).map F.G.subtype
    have hH : (H : Set (𝔾 p)) = (fun y : F.G => (y : 𝔾 p)) '' {y | (S.kummerClass b - bar η) y = 0} := by
      ext y; exact Iff.rfl
    obtain ⟨y, hy, ey⟩ : g⁻¹ * x * g ∈ H :=
      hr.isTau.I_le hr.moving (H := H) (hH ▸ hcl) (Subgroup.mem_map.2 ⟨τ, h2, hτ⟩) ⟨Place.mem_I_smul.1 hx, F.G.mul_mem (F.G.mul_mem (F.G.inv_mem hg) x.2) hg⟩
    have ex : x = (⟨g, hg⟩ : F.G) * y * (⟨g, hg⟩ : F.G)⁻¹ := Subtype.ext (by
      have ey' : (y : 𝔾 p) = g⁻¹ * x * g := ey
      simp [ey', mul_assoc])
    rw [ex, map_conj hc]; exact hy
  have hθ₀ : S.kummerClass b - bar η ∈ S₀.homs (ZMod p) := by
    refine (Lev.mem_homs_zmod _).2 ⟨hc, ((Lev.mem_homs_zmod _).1 hθ).2.1, fun w hw x hx => ?_⟩
    by_cases hwS : w ∈ S
    swap
    · exact ((Lev.mem_homs_zmod _).1 hθ).2.2 w hwS x hx
    by_cases hw1 : ∃ g ∈ F.G, g • q.w = w
    · obtain ⟨g, hg, rfl⟩ := hw1
      refine atτ hP.fst.deep hD hP.fst.tame hqS 1 tau hP.tau (fun g hg hne k => ?_) g hg x hx
      rcases mem_add.1 k with k | ⟨g', hg', e⟩
      · rcases mem_add.1 k with k | ⟨g', hg', e⟩
        exacts [hd1 ((S₀.smul_mem_iff hg).1 k), hne ⟨g', hg', e⟩]
      · refine hd2 (mem_add.2 (.inr ⟨g'⁻¹ * g, F.G.mul_mem (F.G.inv_mem (le hg')) hg, ?_⟩))
        rw [mul_smul, ← e, inv_smul_smul]
    by_cases hw2 : ∃ g ∈ F.G, g • q'.w = w
    · obtain ⟨g, hg, rfl⟩ := hw2
      refine atτ hP.snd.deep hD' hP.snd.tame hqS' (-1) tau' hP.tau' (fun g hg hne k => ?_) g hg x hx
      rcases mem_add.1 k with k | ⟨g', hg', e⟩
      · rcases mem_add.1 k with k | ⟨g', hg', e⟩
        · exact hd2 (.inl ((S₀.smul_mem_iff hg).1 k))
        · refine hd2 (mem_add.2 (.inr ⟨g⁻¹ * g', F.G.mul_mem (F.G.inv_mem hg) (le hg'), ?_⟩))
          rw [mul_smul, e, inv_smul_smul]
      · exact hne ⟨g', hg', e⟩
    have hwp : w ∉ pPlaces p := fun a => hw (S₀.isLevel.pPlaces_subset a)
    have hwT : w ∉ (S₀.add q.w).add q'.w := fun k => by
      rcases mem_add.1 k with k | k
      · exact (mem_add.1 k).elim hw hw1
      · exact hw2 k
    rw [Pi.sub_apply, out w hwT x hx, sub_zero]
    refine kummer_norm_unramified le hS hS' hwS hwp ha (fun g hg y hy => ?_) x hx
    rw [ka]
    refine out' _ (fun k => ?_) y hy
    rcases mem_add.1 k with k | ⟨g', hg', e⟩
    · rcases mem_add.1 k with k | ⟨g', hg', e⟩
      · exact hw ((S₀.smul_mem_iff hg).1 k)
      · exact hw1 ⟨g⁻¹ * g', F.G.mul_mem (F.G.inv_mem hg) (le hg'), by rw [mul_smul, e, inv_smul_smul]⟩
    · exact hw2 ⟨g⁻¹ * g', F.G.mul_mem (F.G.inv_mem hg) (le hg'), by rw [mul_smul, e, inv_smul_smul]⟩
  refine sub_eq_zero.1 (eq_zero_of_van hS₀ hθ₀ fun w hw g hg => ?_)
  have hvS : w ∈ S := h0 hw
  let v : S.primes := ⟨F.prime w, S.prime_mem_primes.2 hvS⟩
  have hv₀ : v.1.place ∈ S₀ := S₀.mem_primes.1 (S₀.prime_mem_primes.2 hw)
  have roots : ∀ u : (S.above le).primes, ∃ x, x ^ p = S.proj v ((S.above le).mapH S le ((S.above le).part {u} a)) := fun u => by
    have hu' := (S.above le).mem_primes.1 u.2
    by_cases hu : F.prime u.1.place = v.1
    · obtain ⟨g', hg', eg⟩ := F.prime_eq_iff.1 hu
      have hu₀ : u.1.place ∈ S₀ := eg ▸ (S₀.smul_mem_iff hg').2 hw
      have hV : Van ((S.above le).kummerClass a) u.1.place := fun y hy => by
        rw [ka]; simp only [bar]; rw [van' _ hu₀ y hy, map_zero]
      obtain ⟨x, hx⟩ := (van_kummerClass_iff_of_hypU hS' ha u).1 hV
      refine ⟨S.proj v ((S.above le).mapH S le ((S.above le).incl u.1 x)), ?_⟩
      rw [← map_pow, ← map_pow, ← map_pow, hx]
      refine congrArg (fun z => S.proj v ((S.above le).mapH S le z)) ((S.above le).ext_proj fun i => ?_)
      rw [(S.above le).proj_part]
      by_cases hi : i = u
      · subst hi; rw [if_pos (Set.mem_singleton _), (S.above le).proj_incl]
      · rw [if_neg (show i ∉ ({u} : Set _) from hi), (S.above le).proj_incl_of_ne (Subtype.coe_ne_coe.2 hi)]
    · obtain ⟨x, hx, hxu⟩ : ∃ x ∈ u.1.place.D ⊓ F'.G, (S.above le).proj u a = cl u.1.D Set.univ x := by
        obtain ⟨x, hx⟩ := toCl_surjective _ _ ((S.above le).proj u a)
        exact ⟨x, x.2, hx.symm.trans (cl_coe x).symm⟩
      have hq : (S.above le).part {u} a = (S.above le).loc u.1.place x := (S.above le).ext_proj fun i => by
        rw [(S.above le).proj_part, (S.above le).loc_place, ← hxu]
        by_cases hi : i = u
        · subst hi; rw [if_pos (Set.mem_singleton _), (S.above le).proj_incl]
        · rw [if_neg (show i ∉ ({u} : Set _) from hi), (S.above le).proj_incl_of_ne (Subtype.coe_ne_coe.2 hi)]
      rw [hq, (S.above le).levelNormHom_loc S le hu' hx.2]
      exact ⟨1, (one_pow _).trans (S.proj_incl_of_ne (Ne.symm hu) _).symm⟩
  have hprod : a = ∏ u : (S.above le).primes, (S.above le).part {u} a := (S.above le).ext_proj fun i => by
    rw [map_prod, Fintype.prod_eq_single i fun u ne => ((S.above le).proj_part {u} i a).trans (if_neg fun h => ne h.symm)]
    exact (((S.above le).proj_part {i} i a).trans (if_pos rfl)).symm
  choose x hx using roots
  have hV : Van (S.kummerClass b) v.1.place := (van_kummerClass_iff_of_hypU hS hb v).2 ⟨∏ u, x u, by
    rw [← Finset.prod_pow, hb_def, congrArg ((S.above le).mapH S le) hprod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun u _ => hx u⟩
  have hm : F.mover w ∈ F.G := F.mover_mem w
  have k1 : S.kummerClass b g = 0 := by
    rw [← map_conj kb.1 ⟨F.mover w, hm⟩ g]
    exact hV _ (by rw [← F.mover_smul w]; exact Place.conj_mem_D_smul.2 hg)
  simp only [Pi.sub_apply, bar]
  rw [k1, hP.van w hw g hg, map_zero, sub_zero]

end ArtinAllFieldsProofs.KummerDualityUnramified
