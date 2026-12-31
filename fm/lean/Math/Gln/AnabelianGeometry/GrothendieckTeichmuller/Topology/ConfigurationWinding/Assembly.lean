import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace H1Asm

theorem wd_of (ha : WindingAndOrder.WDa) (hb : WindingAndOrder.WDb) (hc : WindingAndOrder.WDc) : ModuliFrameLemmas.WindingStatement :=
  ⟨fun X _ f hf => ⟨ha X f hf, (hb X f hf).1, (hb X f hf).2⟩, fun I _ i j k l hij hkl => hc I i j k l hij hkl⟩

theorem ord_of (ha : WindingAndOrder.LaminarListOrders) (hb : WindingAndOrder.UltrametricHasLaminarList) : ModuliFrameLemmas.LaminarListsHaveOrders :=
  fun I _ => ⟨fun L hL => ha I L hL, fun v hs hu => hb I v hs hu⟩

end H1Asm
end PadicSections.GrothendieckTeichmullerTheory
