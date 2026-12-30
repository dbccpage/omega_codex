import Gln.ArtinConjecture.AllFields.BaseChange.GenericPoints.PrimeChain
import Gln.ArtinConjecture.AllFields.BaseChange.GenericPoints.Fibre
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n N : ℕ}
  {w₀ : Place p} {O R Ω : Type} [CommRing O] [IsCoef p O] [CommRing R] [CA.IsCNL R] [PComplete p R] [Field Ω] [CharP Ω p] [Infinite Ω]
  {Th : Theory E O} {x : Pt O (S.Tor (N + 1)) R} {y : R →+* Ω}

theorem stalk_sheet {W : Type} [CommRing W] [IsLocalRing W] [PComplete p W] (P : Th.ComplexesTheorems) (hS : S.Large) (hx : S.Near x) (y : R →+* W)
    (hi : S.IsInterior (x.map ((residue W).comp y)).chr) (ht : tors O _ ≤ RingHom.ker (x.map y)) :
    (Th.sheet x.taylor).map (mapCoeff _ y) = stalkT Th x y ⊔ tors W _ := by
  have nx := Gen.near_taylor hx.seed
  have e : ((tors O _).map x.taylor).map (mapCoeff _ y) = tors W _ := by
    simp only [tors, augIdeal, Ideal.map_span, Set.image_image]
    exact congrArg _ (Set.image_congr fun t h => Gen.taylor_triv (ht (of_sub_one_mem_augIdeal h)))
  rw [← e, stalkT, ← Ideal.map_sup]
  refine le_antisymm ?_ (Ideal.map_mono (P.le_sheet hS nx))
  have nb : ¬ S.bdry O _ ≤ RingHom.ker (x.map ((residue W).comp y)) := fun le => by
    obtain ⟨I, hI, le⟩ := (RingHom.ker_isPrime _).prod_le.1 le
    have hI := (Finset.mem_filter.1 hI).2
    exact hi (fun _ => I) ⟨⟨I.card, Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI.1),
      ((Finset.card_lt_iff_ne_univ _).2 hI.2).trans_eq (Fintype.card_fin _), fun _ => rfl⟩,
      fun a ha => (Pt.augIdeal_le_ker _).1 le _ ⟨a, ha, rfl⟩⟩
  obtain ⟨b, hb, ne⟩ := SetLike.not_le_iff_exists.1 nb
  have un : IsUnit (mapCoeff _ y (x.taylor b)) := by rw [Iwasawa.isUnit_iff]; simpa [Pt.map_apply] using ne
  obtain ⟨B, _, _, z, g, e, -, hz, -⟩ := nx.exists_along
  have := hz.noetherian
  rw [e] at nx un ⊢
  rw [(P.atLevel hS N).sheet_map _ _ hz.near nx, (P.atLevel hS N).T_map _ _ hz.near nx, Sheet.map_pt, ← Ideal.map_sup,
    Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro r hr
  obtain ⟨k, hk⟩ := ((P.atLevel hS N).mem_sheet z hz.near hz.flat r).1 hr
  rw [Ideal.mem_comap, Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (un.pow k)]
  simpa only [map_mul, map_pow, Pt.map_apply] using
    Ideal.mem_map_of_mem (mapCoeff _ y) (Ideal.mem_map_of_mem g (hk _ (Ideal.pow_mem_pow hb k)))

theorem stalk_sheet_field (P : Th.ComplexesTheorems) (hS : S.Large) (hx : S.IsSeedPt x.centre) (hi : S.IsInterior (x.map y).chr) :
    (Th.sheet x.taylor).map (mapCoeff _ y) = stalkT Th x y ⊔ tors Ω _ :=
  stalk_sheet P hS (.of_complete hx) y (fun I c => hi I ⟨c.1, fun a ha =>
    Units.ext ((residue Ω).injective (congrArg Units.val (c.2 a ha)))⟩) (Gen.tors_ker _)

theorem Gen.map_toCl (l : F' ≤ F) (g : F'.G) :
    Cl.map (K := F.G) (L := F'.G) (S := S.set) l le_rfl (toCl _ _ g) = toCl _ _ (Fld.res l g) :=
  congrArg (toCl F.G S.set) (Subtype.ext (show 1 * (g : 𝔾 p) * 1⁻¹ = g by simp))
theorem Gen.isTowerLayer_of_isTowers (h : IsTowers S ψ ξ) : IsTowerLayer S ψ ξ := h.isTowerLayer_above (isLayer_zero ψ)
theorem Gen.van_layer (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (hw : w₀ ∈ S) (v : Van ψ' w₀) : Van ψ w₀ :=
  h.lines.elim fun _ L => (L.split _ hw ((h.van_iff l hw).1 v)).1
theorem Gen.isTowerLayerLink_of_isTowerLink (h : IsTowers S ψ ξ) {𝔭} (h𝔭 : IsTowerLink S ψ ξ 𝔭) : IsTowerLayerLink S ψ 𝔭 := by
  have e : Cl.map (K := F.G) (L := F.G) (S := S.set) le_rfl le_rfl = .id _ :=
    ContinuousMonoidHom.ext ((toCl_surjective _ _).forall.2 fun g => Gen.map_toCl le_rfl g)
  have : IsTowerLayerLink S ψ (𝔭.comap (push ℤ_[p] (Cl.map (K := F.G) (L := F.G) (S := S.set) le_rfl le_rfl)).toRingHom) :=
    h𝔭.isTowerLayerLink_above h (isLayer_zero ψ)
  rw [e] at this
  convert this
  ext; simp
theorem Gen.norm_norm {F'' : Fld E} (l : F' ≤ F) (l' : F'' ≤ F') (𝔭 : Ideal S.Λ) :
    (𝔭.comap (norm S l)).comap (norm (S.above l) l') = 𝔭.comap (norm S (l'.trans l)) := by
  have e : (Cl.map (K := F.G) (L := F'.G) (S := S.set) l le_rfl).comp (Cl.map (K := F'.G) (L := F''.G) l' le_rfl) =
      Cl.map (K := F.G) (L := F''.G) (l'.trans l) le_rfl :=
    ContinuousMonoidHom.ext ((toCl_surjective _ _).forall.2 fun g =>
      ((congrArg _ (Gen.map_toCl (S := S.above l) l' g)).trans (Gen.map_toCl (S := S) l _)).trans (Gen.map_toCl (l'.trans l) g).symm)
  exact Ideal.ext fun μ => Iff.of_eq (congrArg (· ∈ 𝔭) ((push_push _ _ μ).trans (congrArg (push ℤ_[p] · μ) e)))

theorem Gen.link_above (P : Th.ComplexesTheorems) (h : IsTowerSeed S ψ ξ x.centre) (l : IsLayer ψ n ψ') {i j} (lt : i < j) {𝔮}
    (e : 𝔮 = (S.above l.le).ratios (bc x l.le).centre i j) (z : (S.above l.le).zeta ∈ 𝔮) :
    ∃ 𝔭, IsTowerLink S ψ ξ 𝔭 ∧ 𝔮 = 𝔭.comap (norm S l.le) := by
  obtain ⟨_, L⟩ := h.towers.lines
  obtain ⟨g, -, hg⟩ := L.moves
  obtain ⟨-, -, G, U, -⟩ := l.spec h.towers.hom fun e => hg (congrFun e g)
  obtain ⟨u, c, hc⟩ := kida l.le G U
  rw [Pt.centre_pull, (ratios_baseChangeSeed l.le (P.hypU (Gen.isTowerLayer_of_isTowers h.towers).large) (P.hypU (h.towers.isTowerLayer_above l).large) h.seed.eis_le).2.1] at e
  refine ⟨_, h.link i j lt ?_, e⟩
  have pr : (S.ratios x.centre i j).IsPrime := h.seed.prime.comap _
  have hp : (p : S.Λ) ∈ S.ratios x.centre i j := by rw [Ideal.mem_comap, map_natCast]; exact h.seed.eis_le Lev.p_mem_eis
  rw [e, Ideal.mem_comap] at z
  exact pr.mem_of_pow_mem _ ((Ideal.unit_mul_mem_iff_mem _ u.isUnit).1
    ((Submodule.sub_mem_iff_right _ z).1 (hc ▸ Ideal.mul_mem_right c _ hp)))

variable (P : Th.ComplexesTheorems) (hx : S.IsChart x) (hy : RingHom.ker y = Th.sheet x ⊔ Ideal.span {(p : R)})
include P hx hy

theorem cuts_generic (le : F' ≤ F) (hS : S.Large) (hS' : (S.above le).Large) (hs : (S.above le).IsSeedPt (bc x le).centre)
    (hU : ∀ a ∈ S.U, ∃ b ∈ (S.above le).U, (S.above le).mapH S le b = a ^ p ^ n)
    (A : Fin (N + 1) → Set (S.above le).H) (m r : Fin (N + 1) → ℕ) (h0 : CutsCl _ (A 0) (m 0) (r 0))
    (h : ∀ i j, i < j → ∀ 𝔭, 𝔭 = (S.above le).ratios (bc x le).centre i j → (S.above le).zeta ∈ 𝔭 →
      (∃ a ∈ (S.above le).U, a ∈ A j ∧ (S.above le).zetaDifferential ((S.above le).kummerClass a) ∉ 𝔭) ∧
      ∃ a ∈ (S.above le).U, a ∈ A j ∧ IsOfFinOrder ((S.above le).mapH S le a) ∧ CutsLink _ 𝔭 a (A j) (m j) (r j)) :
    Cuts ((Th.sheet (bc x le).taylor).map (mapCoeff _ y) ⊔ augIdeal Ω (⋃ j, (S.above le).emb j '' A j)) (∑ j, m j) (∏ j, r j) :=
  Gen.bounds P hx hy hS hS' _ hs (fun _ => Gen.norm_U le) hU (⋃ j, (S.above le).emb j '' A j) A
    (fun j b hb => Set.mem_iUnion.2 ⟨j, b, hb, rfl⟩) m r h0 h

variable (h : IsTowerSeed S ψ ξ x.centre)
include h

theorem generic_interior (l : IsLayer ψ n ψ') : (S.above l.le).IsInterior ((bc x l.le).map y).chr := by
  rintro I ⟨hI, c⟩
  have hS := (Gen.isTowerLayer_of_isTowers h.towers).large
  have hS' := (h.towers.isTowerLayer_above l).large
  obtain ⟨𝔱, le, ht⟩ := exists_general h.seed
  obtain ⟨_, L⟩ := h.towers.lines
  obtain ⟨g, -, hg⟩ := L.moves
  obtain ⟨v⟩ := Gen.primes_nonempty hS'
  have k := (Pt.augIdeal_le_ker ((bc x l.le).map y) (s := (S.above l.le).torusElementOfFamily I '' (S.above l.le).U)).2 (Set.forall_mem_image.2 c)
  have e : I = fun _ => I v := funext fun u => general_regular_above hS ht h.towers.hom (fun e => hg (congrFun e g)) l (P.hypU hS') I hI
    (fun μ hμ => Gen.comap_le_seed P hx hS ht.1 le (hy.le (k hμ))) u v
  refine P.not_famIdeal_le hS hx ht.1 le (general_regular hS ht) (I := fun _ => I v) (hI.imp fun r t => ⟨t.1, t.2.1, fun _ => t.2.2 v⟩) ?_
  rw [← hy, Ideal.map_le_iff_le_comap]
  refine augIdeal_le.2 (Set.forall_mem_image.2 fun a ha => ?_)
  obtain ⟨b, hb, eb⟩ := h.towers.exists_norm_pow l (P.hypU hS') ha
  have e2 : (S.above l.le).toTor S _ l.le ((S.above l.le).torusElementOfFamily I b) = S.torusElementOfFamily (fun _ => I v) (a ^ p ^ n) := by
    rw [e, Lev.torusElementOfFamily_const, Lev.torusElementOfFamily_const]
    exact funext fun i => (apply_ite ((S.above l.le).mapH S l.le) _ _ _).trans (by rw [eb, map_one])
  have := congrArg Units.val (c b hb)
  rw [Pt.coe_chr_map, Pt.chr_pull, e2, map_pow, map_pow, Units.val_pow_eq_pow_val] at this
  rw [Ideal.mem_comap, Gen.chr_sub_one]
  exact Gen.sub_one_mem_of_pow (p := p) (k := n) (RingHom.ker_isPrime y).isRadical (by simp) (by rw [RingHom.mem_ker, map_sub, this]; simp)

theorem generic_interior₀ : S.IsInterior (x.map y).chr := by
  have : S.IsInterior ((x.pull (S.toTor S _ le_rfl)).map y).chr := generic_interior P hx hy h (isLayer_zero ψ)
  rwa [Lev.toTor_self, Pt.pull_id] at this

theorem Gen.bounds_layer (l : IsLayer ψ n ψ') : Gen.Bounds Th (bc x l.le) y fun a => IsOfFinOrder ((S.above l.le).mapH S l.le a) :=
  Gen.bounds P hx hy (Gen.isTowerLayer_of_isTowers h.towers).large (h.towers.isTowerLayer_above l).large _ (h.above l) (fun _ => Gen.norm_U l.le)
    fun _ => h.towers.exists_norm_pow l (P.hypU (h.towers.isTowerLayer_above l).large)
theorem Gen.bounds_zero : Gen.Bounds Th x y IsOfFinOrder := by
  have : Gen.Bounds Th (x.pull (S.toTor S _ le_rfl)) y fun a => IsOfFinOrder (S.mapH S le_rfl a) :=
    Gen.bounds_layer P hx hy h (isLayer_zero ψ)
  rwa [Lev.toTor_self, Pt.pull_id, Lev.levelNormHom_self] at this

variable (hw : w₀ ∈ S) (hd : w₀.IsDeep F.G) (hv : ¬ Van ψ w₀)
include hw hd hv

theorem generic_embed : maximalIdeal _ ≤ stalkT Th x y ⊔ augIdeal Ω (seen S ψ w₀ N) := by
  have s := Gen.isTowerLayer_of_isTowers h.towers
  refine Gen.drop_pow (A := seen S (bar ψ) w₀ N) ?_ (fun _ => Gen.tors_seen s.hom) fun _ => s.seen_bar
  rw [← stalk_sheet_field P s.large h.seed (generic_interior₀ P hx hy h)]
  refine (Gen.bounds_zero P hx hy h).embed (s.cutsCl_embed hw hv) ?_ (fun j _ hb => Gen.emb_seen s.hom hb j) ?_
  · rintro b (hb | ⟨g, rfl⟩)
    exacts [Gen.emb_seen s.hom hb.1 0, Gen.loc_seen s.hom g]
  rintro i j lt _ rfl z
  have k := Gen.isTowerLayerLink_of_isTowerLink h.towers (h.link i j lt z)
  exact ⟨(k.exists_unit s).imp fun _ t => ⟨t.1, t.2.1.1, t.2.2⟩, 1, one_mem _, Gen.tors_nrm s.hom .one, .one, k.cuts_embed s⟩

theorem generic_embed₂ (l : IsLayer ψ 1 ψ') :
    maximalIdeal _ ≤ stalkT Th (bc x l.le) y ⊔ augIdeal Ω (seen _ ψ' w₀ N ∩ seen _ (ψ' + ξ ∘ Fld.res l.le) w₀ N) := by
  have s := h.towers.isTowerLayer_above l
  refine Gen.drop_pow (A := seen _ (bar ψ') w₀ N ∩ seen _ (bar (ξ ∘ Fld.res l.le)) w₀ N) ?_
    (fun _ t => ⟨Gen.tors_seen s.hom t, Gen.tors_seen s.hom' t⟩) fun _ => s.seen_bar₂
  rw [← stalk_sheet_field (x := bc x l.le) P s.large (h.above l) (generic_interior P hx hy h l)]
  refine (Gen.bounds_layer P hx hy h l).embed (B := nrm _ (bar ψ') ∩ nrm _ (bar (ξ ∘ Fld.res l.le)))
    (s.cutsCl_embed hw fun v => hv (Gen.van_layer h.towers l hw v)) ?_
    (fun j _ hb => ⟨Gen.emb_seen s.hom hb.1 j, Gen.emb_seen s.hom' hb.2 j⟩) ?_
  · rintro b (hb | ⟨g, rfl⟩)
    exacts [⟨Gen.emb_seen s.hom hb.1 0, Gen.emb_seen s.hom' hb.2 0⟩, ⟨Gen.loc_seen s.hom g, Gen.loc_seen s.hom' g⟩]
  intro i j lt 𝔮 e z
  obtain ⟨𝔭, k, rfl⟩ := Gen.link_above P h l lt e z
  exact ⟨(k.isTowerLayerLink_above h.towers l).exists_unit s, (k.cuts_embed h.towers l).imp fun _ t => ⟨t.1, t.2.2.1, t.2.1, t.2.2.2⟩⟩

theorem generic_fixed (l : IsLayer ψ n ψ') {g₀ : F.G} (h₀ : ψ g₀ = 1) (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G) {k : ℕ} (hk : k ≤ n) :
    ∃ r, Cuts (stalkT Th (bc x l.le) y ⊔ augIdeal Ω (lam _ ψ' w₀ N) ⊔
      augIdeal Ω (Set.range fun t => (⇑(torMap (N + 1) ((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg)))^[p ^ k] t / t))
      (p ^ k * ((N + 1) * splitRank S ψ)) r := by
  refine Gen.cuts_radical fun K rad hK => ?_
  rw [sup_le_iff, sup_le_iff, augIdeal_le, augIdeal_le, Set.forall_mem_range] at hK
  obtain ⟨⟨kT, kl⟩, kg⟩ := hK
  obtain ⟨F₁, ψ₁, l₁⟩ := exists_layer h.towers.hom k
  have l₂ : IsLayer ψ₁ (n - k) ψ' := l₁.trans_iff.2 (by rwa [Nat.add_sub_cancel' hk])
  have s := h.towers.isTowerLayer_above l
  have s₁ := h.towers.isTowerLayer_above l₁
  have hB : ∀ j, ∀ b ∈ (S.above l.le).mapH (S.above l₁.le) l₂.le ⁻¹' torsionUniformiserSubgroup _ ψ₁, of Ω ((S.above l.le).emb j b) - 1 ∈ K := fun j b hb => by
    have e : ψ (g₀ ^ p ^ k) = p ^ k • ψ g₀ := map_pow (MonoidHom.mk' (fun g => Multiplicative.ofAdd (ψ g)) h.towers.hom.1) g₀ _
    rw [h₀, nsmul_eq_mul, Nat.cast_pow] at e
    let g₁ : F₁.G := ⟨(g₀ : 𝔾 p) ^ p ^ k, (l₁.mem_iff (g₀ ^ p ^ k)).2 ⟨1, e⟩⟩
    have h₁ : ψ₁ g₁ = 1 := mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) ((l₁.eq g₁).trans e)
    obtain ⟨hm, it⟩ := Gen.conj_pow (N := N + 1) (S.above l.le) hg (fun w hw => (S.smul_mem_iff g₀.2).2 hw) (p ^ k)
    obtain ⟨e, t, H⟩ : ∃ (e : ℕ) (t : (S.above l.le).H), (S.above l.le).emb j (b ^ p ^ e / ((S.above l.le).levelConjugationHom (S.above l.le) _ hm t / t)) ∈
      Subgroup.closure (lam (S.above l.le) ψ' w₀ N) := s₁.mem_closure_lam_up_to_torsion l₂ h₁ hm hb w₀ j
    have H := (Subgroup.closure_le (Lev.Sd.ch K).ker).2 (fun t ht => Lev.Sd.character_eq_one_iff_sub_one_mem.2 (kl t ht)) H
    rw [map_div, map_div, it, MonoidHom.mem_ker, map_div, Lev.Sd.character_eq_one_iff_sub_one_mem.2 (kg _), div_one, Lev.Sd.character_eq_one_iff_sub_one_mem, map_pow, map_pow] at H
    exact Gen.sub_one_mem_of_pow rad (Gen.p_mem K) H
  rw [mul_left_comm, ← (h.towers.ranks l₁).1]
  refine (Gen.bounds_layer P hx hy h l).dim (B₀ := (S.above l.le).mapH (S.above l₁.le) l₂.le ⁻¹' torsionUniformiserSubgroup _ ψ₁ ∪ Set.range ((S.above l.le).loc w₀))
    (h.above l) (s₁.cutsCl_fixed l₂ (P.hypU s.large) hw (hd.mono l₁.le) fun v => hv (Gen.van_layer h.towers l₁ hw v)) ?_ ?_ hB s.large ?_
  · rw [stalk_sheet_field (x := bc x l.le) P s.large (h.above l) (generic_interior P hx hy h l)]
    exact sup_le kT (Gen.tors_le_of rad (Gen.p_mem K))
  · rintro b (hb | ⟨g, rfl⟩)
    · exact hB 0 b hb
    by_cases hg : g ∈ w₀.D ⊓ F'.G
    · exact kl _ ⟨0, w₀, ⟨g, hg.2⟩, rfl, hd.mono l.le, fun v => hv (Gen.van_layer h.towers l hw v), .inr ⟨rfl, rfl⟩⟩
    · rw [Lev.loc_of_not_mem_D _ hg, map_one, map_one, sub_self]; exact zero_mem _
  intro i j lt 𝔮 e z
  obtain ⟨𝔭, lk, rfl⟩ := Gen.link_above P h l lt e z
  obtain ⟨a, a1, a2, a3⟩ := (lk.isTowerLayerLink_above h.towers l₁).cuts_fixed s₁ l₂ (P.hypU s.large)
  rw [Gen.norm_norm] at a3
  have := ((S.above l₁.le).mapH S l₁.le).toMonoidHom.isOfFinOrder a2
  exact ⟨a, a1, fun v => .inl (((S.above l₁.le).proj v).toMonoidHom.isOfFinOrder a2),
    (congrArg IsOfFinOrder (Lev.levelNormHom_levelNormHom (S'' := S.above l.le) (S' := S.above l₁.le) (S := S) l₂.le l₁.le Set.inter_subset_left a)).mp this, a3⟩

theorem generic_fibre : ∃ r, Cuts (stalkT Th x y ⊔ augIdeal Ω (lam S ψ w₀ N)) ((N + 1) * splitRank S ψ) r := by
  obtain ⟨g, -, h₀, -⟩ := h.towers.onto w₀ hw hv 1 0
  have hg : ∀ a ∈ F.G, (g : 𝔾 p) * a * (g : 𝔾 p)⁻¹ ∈ F.G := fun a ha => mul_mem (mul_mem g.2 ha) (inv_mem g.2)
  obtain ⟨r, c⟩ : ∃ r, Cuts (stalkT Th (x.pull (S.toTor S _ le_rfl)) y ⊔ augIdeal Ω (lam S ψ w₀ N) ⊔
      augIdeal Ω (Set.range fun t => (⇑(torMap (N + 1) (S.levelConjugationHom S g hg)))^[p ^ 0] t / t)) (p ^ 0 * ((N + 1) * splitRank S ψ)) r :=
    generic_fixed P hx hy h hw hd hv (isLayer_zero ψ) h₀ hg le_rfl
  rw [Lev.toTor_self, Pt.pull_id, pow_zero, one_mul, Function.iterate_one] at c
  refine ⟨r, c.of_le (sup_le le_rfl (augIdeal_le.2 (Set.forall_mem_range.2 fun t => ?_)))⟩
  have : torMap (N + 1) (S.levelConjugationHom S g hg) t = t := funext fun i =>
    S.eq_of_loc (S.levelConjugationHom S g hg) (.id _) (fun w hw a ha => (S.levelConjugationHom_loc S _ hw ha.2).trans (S.loc_smul g.2)) (t i)
  rw [this, div_self', map_one, sub_self]; exact zero_mem _

end ArtinAllFields.BaseChange₃
