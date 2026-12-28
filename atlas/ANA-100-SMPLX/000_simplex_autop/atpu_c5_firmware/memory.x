/* Pico 2: 4 MiB flash; use the contiguous 512 KiB SRAM window. */
MEMORY {
  FLASH : ORIGIN = 0x10000000, LENGTH = 4096K
  RAM : ORIGIN = 0x20000000, LENGTH = 512K
}
/* RP2350 boot ROM discovers the image definition in the first 4 KiB. */
SECTIONS {
  .start_block : ALIGN(4) { KEEP(*(.start_block)); } > FLASH
} INSERT AFTER .vector_table;
_stext = ADDR(.start_block) + SIZEOF(.start_block);
